module

public import Erdos883.AnalyticTailMoment

@[expose] public section

/-! Cross-multiplication checks the finite Euler products using natural numbers.
Bernoulli's inequality and the reciprocal-square sum bound control the tail. -/

namespace Erdos883.AnalyticTail
open Finset

private def num (s p : ℕ) := (p-1)^(s+1) + p^s
private def den (s p : ℕ) := p*(p-1)^s

private theorem euler_head {s a b L K : ℕ} (hK : 0 < K)
    (h : K * ∏ p ∈ primesFrom a b, num s p ≤ L * ∏ p ∈ primesFrom a b, den s p) :
    ∏ p ∈ primesFrom a b, (1 + gain s p / p) ≤ (L:ℝ)/K := by
  have hp p (hi : p ∈ primesFrom a b) : 1 < p := (mem_filter.mp hi).2.one_lt
  have e p (hi : p ∈ primesFrom a b) : 1 + gain s p / p = (num s p : ℝ) / den s p := by
    have h₁ : (1:ℝ) < p := by exact_mod_cast hp p hi
    have h₂ : (p:ℝ)-1 ≠ 0 := by linarith
    simp only [num,den,Nat.cast_add,Nat.cast_pow,Nat.cast_mul,Nat.cast_sub (hp p hi).le,
      Nat.cast_one,gain,div_pow,pow_succ]
    field_simp
    ring
  have hpos : 0 < ∏ p ∈ primesFrom a b, (den s p : ℝ) := by
    apply prod_pos
    intro p hi
    have := hp p hi
    exact_mod_cast (Nat.mul_pos (by omega) (pow_pos (show 0 < p-1 by omega) s) : 0 < den s p)
  rw [prod_congr rfl e,prod_div_distrib,div_le_div_iff₀ hpos (Nat.cast_pos.mpr hK)]
  rw [← Nat.cast_prod,← Nat.cast_prod]
  exact_mod_cast (by simpa only [mul_comm] using h : (∏ p ∈ primesFrom a b, num s p)*K ≤ _)

private theorem gain_bound {p s C : ℕ} (hp : 2 ≤ p) (hC : s*p+C*s ≤ C*p) :
    gain s p / p ≤ C * (1/(p:ℝ)^2) := by
  have hp₁ : (1:ℝ) < p := by exact_mod_cast hp
  have hp₀ : (0:ℝ) < p := by linarith
  have hCr : (s:ℝ)*p+C*s ≤ C*p := by exact_mod_cast hC
  have hinv : (1:ℝ)/p ≤ 1 := (div_le_one hp₀).mpr hp₁.le
  have hbern := one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ -(1/(p:ℝ))) s
  have he : (p:ℝ)/(p-1) = (1 + -(1/(p:ℝ)))⁻¹ := by
    rw [← sub_eq_add_neg,show 1-1/(p:ℝ) = (p-1)/p by field_simp,inv_div]
  have hmul := mul_le_mul_of_nonneg_left hbern
    (show (0:ℝ) ≤ 1+C/(p:ℝ) by positivity)
  have hnum : 1 ≤ (1+C/(p:ℝ))*(1+(s:ℝ)* -(1/(p:ℝ))) := by
    field_simp
    nlinarith
  have hbase : 0 < (1:ℝ) + -(1/(p:ℝ)) := by
    have := (div_lt_one hp₀).mpr hp₁; linarith
  have hu := (div_le_iff₀ (pow_pos hbase s)).mpr (hnum.trans hmul)
  unfold gain
  rw [he,inv_pow,← one_div]
  calc
    _ ≤ ((C:ℝ)/p)/p := div_le_div_of_nonneg_right (by linarith) hp₀.le
    _ = _ := by ring

private theorem euler_bound {s a M n C : ℕ} (hM : 2 ≤ M) (hMn : M ≤ n)
    (hC : ∀ p ≥ M, s*p+C*s ≤ C*p) (hCM : (C:ℝ) / (M-1:ℕ) < 1)
    {L : ℝ} (hhead : ∏ p ∈ primesFrom a (M-1), (1 + gain s p/p) ≤ L) :
    ∏ p ∈ primesFrom a n, (1 + gain s p / p) ≤ L * (1/(1-(C:ℝ)/(M-1:ℕ))) := by
  let P := primesFrom a n
  let H := primesFrom a (M-1)
  have hHP : H ⊆ P := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,by omega⟩,hp⟩
  have htail : P \ H ⊆ Icc M n := by
    intro p hp
    obtain ⟨h,hh⟩ := mem_sdiff.mp hp
    obtain ⟨hi,hp'⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_Icc.mp hi
    apply mem_Icc.mpr
    refine ⟨?_,hb⟩
    by_contra! h
    exact hh (mem_filter.mpr ⟨mem_Icc.mpr ⟨ha,by omega⟩,hp'⟩)
  let g p := gain s p / (p:ℝ)
  have hg p (hp : p ∈ P) : 0 ≤ g p := div_nonneg
    (gain_nonneg _ (mem_filter.mp hp).2.two_le) (by positivity)
  have hsum : ∑ p ∈ P \ H, g p ≤ (C:ℝ)/(M-1:ℕ) := calc
    _ ≤ ∑ p ∈ P \ H, (C:ℝ)*(1/(p:ℝ)^2) := by
      apply sum_le_sum
      intro p hp
      have hm := (mem_Icc.mp (htail hp)).1
      exact gain_bound (hM.trans hm) (hC p hm)
    _ ≤ ∑ p ∈ Icc M n, (C:ℝ)*(1/(p:ℝ)^2) :=
      sum_le_sum_of_subset_of_nonneg htail (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← mul_sum,div_eq_mul_inv]
      simpa only [one_div] using mul_le_mul_of_nonneg_left (sum_inv_sq_le (b := n) hM) (Nat.cast_nonneg (α := ℝ) C)
  have hprod : ∏ p ∈ P \ H, (1+g p) ≤ Real.exp ((C:ℝ)/(M-1:ℕ)) := calc
    _ ≤ ∏ p ∈ P \ H, Real.exp (g p) := by
      have hmono : ∀ s : Finset ℕ, (∀ p ∈ s, 0 ≤ g p) →
          ∏ p ∈ s, (1 + g p) ≤ ∏ p ∈ s, Real.exp (g p) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; simp
        | insert a t ha ih =>
          intro hgt
          rw [prod_insert ha, prod_insert ha]
          have hga : 0 ≤ g a := hgt a (mem_insert_self a t)
          have ha_le : 1 + g a ≤ Real.exp (g a) := by linarith [Real.add_one_le_exp (g a)]
          have ht_nonneg : 0 ≤ ∏ p ∈ t, (1 + g p) :=
            prod_nonneg fun p hp => by have := hgt p (mem_insert_of_mem hp); linarith
          exact mul_le_mul ha_le (ih fun p hp => hgt p (mem_insert_of_mem hp)) ht_nonneg (by linarith)
      exact hmono (P \ H) (fun p hp => hg p (mem_sdiff.mp hp).1)
    _ ≤ _ := by rw [← Real.exp_sum]; exact Real.exp_le_exp.mpr hsum
  change ∏ p ∈ P, (1+g p) ≤ _
  rw [← prod_sdiff hHP,mul_comm]
  apply mul_le_mul hhead (hprod.trans (Real.exp_bound_div_one_sub_of_interval (by positivity) hCM))
    (prod_nonneg fun p hp => by have := hg p (mem_sdiff.mp hp).1; linarith)
  exact (prod_nonneg fun p hp => by have := hg p (hHP hp); change 0 ≤ 1+g p; linarith).trans hhead

private def smallPrime (p : ℕ) :=
  decide (2 ≤ p) && (List.range 30).all (fun i => p % (i+2) != 0 || p == i+2)

private theorem smallPrime_spec {p : ℕ} (hp : p < 1000) : smallPrime p ↔ p.Prime := by
  simp only [smallPrime,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  constructor
  · rintro ⟨hp₂,h⟩
    by_contra hn
    have hs := Nat.minFac_sq_le_self (by omega) hn
    have hl := Nat.minFac_prime (by omega : p ≠ 1) |>.two_le
    have hu : p.minFac < 32 := by nlinarith
    have hd := h (p.minFac-2) (by omega)
    rw [Nat.sub_add_cancel hl] at hd
    exact hn ((Nat.prime_def_minFac).mpr ⟨hp₂,(hd.resolve_left
      (not_not_intro (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd _)))).symm⟩)
  · intro h
    refine ⟨h.two_le, fun i _ => ?_⟩
    by_cases hd : p % (i+2) = 0
    · exact Or.inr (((Nat.dvd_prime h).mp (Nat.dvd_of_mod_eq_zero hd)).resolve_left (by omega)).symm
    · exact Or.inl hd

private theorem head_set {a b : ℕ} (hb : b < 1000) :
    primesFrom a b = (Icc a b).filter (smallPrime ·) := by
  ext p
  simp only [primesFrom,mem_filter]
  exact and_congr_right (fun h => (smallPrime_spec ((mem_Icc.mp h).2.trans_lt hb)).symm)

set_option maxRecDepth 8192 in
private theorem head4 : 10 * ∏ p ∈ primesFrom 3 99, num 4 p ≤
    39 * ∏ p ∈ primesFrom 3 99, den 4 p := by
  rw [head_set (by decide : 99 < 1000)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem head36 : 100 * ∏ p ∈ primesFrom 17 999, num 36 p ≤
    356 * ∏ p ∈ primesFrom 17 999, den 36 p := by
  rw [head_set (by decide : 999 < 1000)]
  decide +kernel

theorem euler_four {n : ℕ} (hn : 100 ≤ n) :
    ∏ p ∈ primesFrom 3 n, (1 + gain 4 p / p) ≤ 42/10 :=
  (euler_bound (M := 100) (C := 5) (by decide) hn (by omega) (by norm_num)
    (euler_head (by decide) head4)).trans (by norm_num)

theorem euler_thirtysix {n : ℕ} (hn : 1000 ≤ n) :
    ∏ p ∈ primesFrom 17 n, (1 + gain 36 p / p) ≤ 371/100 :=
  (euler_bound (s := 36) (a := 17) (M := 1000) (C := 38) (by decide) hn (by omega) (by norm_num)
    (euler_head (s := 36) (a := 17) (b := 999) (L := 356) (K := 100) (by decide) head36)).trans (by norm_num)

end Erdos883.AnalyticTail
