module

public import Erdos883.PeriodBound
public import Erdos883.OrderedHall

@[expose] public section

namespace Erdos883.AnalyticMid
open Finset

def small (v : ℕ) := v.primeFactors ∩ Q5
def large (v : ℕ) := v.primeFactors \ Q5
def divisor (S : Finset ℕ) := ∏ p ∈ S, p
def survival (S : Finset ℕ) : ℚ := ∏ p ∈ S, (1 - 1 / (p : ℚ))

theorem small_sub (v : ℕ) : small v ⊆ Q5 := inter_subset_right

theorem large_prime {p v : ℕ} (h : p ∈ large v) : p.Prime :=
  Nat.prime_of_mem_primeFactors (mem_sdiff.mp h).1

theorem large_ge {p v : ℕ} (hv : Odd v) (h : p ∈ large v) : 17 ≤ p := by
  have hp := large_prime h
  have hnd := (mem_sdiff.mp h).2
  have hpd := Nat.dvd_of_mem_primeFactors (mem_sdiff.mp h).1
  have h2 : p ≠ 2 := by rintro rfl; obtain ⟨i, rfl⟩ := hv; omega
  by_contra! hlt
  have prime_cases : ∀ i : Fin 17, i.val.Prime → i.val = 2 ∨ i.val ∈ Q5 := by decide
  exact (prime_cases ⟨p,hlt⟩ hp).elim h2 hnd

theorem divisor_dvd {v : ℕ} {T : Finset ℕ} (h : T ⊆ v.primeFactors) : divisor T ∣ v :=
  (prod_dvd_prod_of_subset _ _ _ h).trans (Nat.prod_primeFactors_dvd v)

theorem split_dvd {v : ℕ} {T : Finset ℕ} (h : T ⊆ large v) :
    divisor (small v) * divisor T ∣ v := by
  have hd : Disjoint (small v) T := by
    rw [disjoint_left]
    intro p hp ht
    exact (mem_sdiff.mp (h ht)).2 (mem_inter.mp hp).2
  unfold divisor
  rw [← prod_union hd]
  exact divisor_dvd (union_subset inter_subset_left (h.trans sdiff_subset))

def basePrime (i : ℕ) : ℕ :=
  [17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,
   109,113,127,131,137,139,149][i]?.getD 151
def baseProd (j m : ℕ) := ∏ i ∈ range m, basePrime (j+i)
def baseSum (j m : ℕ) : ℚ := ∑ i ∈ range m, 1 / (basePrime (j+i) : ℚ)

private theorem base_le {v j : ℕ} (hj : j < 22) (hcut : ∀ p ∈ large v, basePrime j ≤ p)
    (i : Fin (large v).card) (hi : i.val < 8) :
    basePrime (j+i) ≤ (large v).orderEmbOfFin rfl i := by
  let e := (large v).orderEmbOfFin rfl
  by_contra! h
  have test : ∀ a : Fin 22, ∀ b : Fin 8, ((range (basePrime (a.val+b.val))).filter
      fun p => basePrime a ≤ p ∧ p.Prime).card ≤ b.val := by decide +kernel
  have bound : (univ : Finset (Fin (i.val+1))).card ≤
      ((range (basePrime (j+i))).filter fun p => basePrime j ≤ p ∧ p.Prime).card := by
    apply card_le_card_of_injOn (fun j => e ⟨j.val, by omega⟩)
    · intro j _
      have hm := (large v).orderEmbOfFin_mem rfl (⟨j.val, by omega⟩ : Fin (large v).card)
      refine mem_filter.mpr ⟨mem_range.mpr ?_, hcut _ hm, large_prime hm⟩
      exact (e.monotone (show (⟨j.val, by omega⟩ : Fin (large v).card) ≤ i from
        Fin.le_def.mpr (show j.val ≤ i.val by omega))).trans_lt h
    · intro a _ b _ hab
      exact Fin.ext (congrArg (fun z : Fin (large v).card => z.val) (e.injective hab))
  simp at bound
  have ht := test ⟨j,hj⟩ ⟨i.val,hi⟩
  dsimp only at ht
  omega

theorem shape {n v j : ℕ} (hv : v ∈ odds n) (hn : n ≤ 1000000000)
    (hj : j < 22) (hcut : ∀ p ∈ large v, basePrime j ≤ p) :
    (large v).card < 8 ∧ divisor (small v) * baseProd j (large v).card ≤ n ∧
      sLarge v ≤ (baseSum j (large v).card : ℝ) := by
  obtain ⟨hI, ho⟩ := mem_filter.mp hv
  obtain ⟨hv₁,hvn⟩ := mem_Icc.mp hI
  have hprod := Nat.le_of_dvd hv₁ (split_dvd (v := v) (Subset.rfl : large v ⊆ large v))
  have hp : divisor (large v) ≤ v := Nat.le_of_dvd hv₁ (divisor_dvd sdiff_subset)
  have powBound : 17^(large v).card ≤ divisor (large v) :=
    le_trans (by simp) (prod_le_prod' (s := large v) (f := fun _ => 17) (g := id)
      (fun p h => large_ge ho h))
  have hm : (large v).card < 8 := by
    by_contra! hh
    have := Nat.pow_le_pow_right (by decide : 0 < 17) hh
    omega
  let e := (large v).orderEmbOfFin rfl
  have he (i : Fin (large v).card) : basePrime (j+i) ≤ e i := base_le hj hcut i (by omega)
  have hpos : ∀ a : Fin 22, ∀ i : Fin 8, 0 < basePrime (a.val+i.val) := by decide
  refine ⟨hm, ?_, ?_⟩
  · apply le_trans _ (hprod.trans hvn)
    apply Nat.mul_le_mul_left
    unfold divisor baseProd
    rw [← Fin.prod_univ_eq_prod_range]
    conv_rhs => rw [← (large v).map_orderEmbOfFin_univ rfl, prod_map]
    exact prod_le_prod' (fun i _ => he i)
  · unfold sLarge
    change (∑ p ∈ large v, (1 : ℝ) / p) ≤ _
    unfold baseSum
    push_cast
    rw [← Fin.sum_univ_eq_sum_range]
    conv_lhs => rw [← (large v).map_orderEmbOfFin_univ rfl, sum_map]
    apply sum_le_sum
    intro i _
    apply one_div_le_one_div_of_le
    · exact_mod_cast hpos ⟨j,hj⟩ ⟨i.val, by omega⟩
    · exact_mod_cast he i

def lowerWeight (x : ℕ) (S : Finset ℕ) (m : ℕ) (s : ℚ) : ℚ :=
  survival S * (1 - s - 2*s^2) - (3551/1001)*(1+2*m)/((3/5)*x)

theorem weight_ge {v x m : ℕ} {s : ℚ} (hm : (large v).card ≤ m)
    (hs : sLarge v ≤ (s : ℝ)) (hs' : s ≤ 1/2) :
    (lowerWeight x (small v) m s : ℝ) ≤ quadBonfWeight x (3/10) v := by
  have hs₀ : 0 ≤ sLarge v := sum_nonneg (fun _ _ => by positivity)
  have hs₁ : sLarge v ≤ 1/2 := hs.trans (by simpa using (Rat.cast_le (K := ℝ)).mpr hs')
  have hmul := prod_one_sub_inv_nonneg (S := small v) (fun p h =>
    Nat.prime_of_mem_primeFactors (mem_inter.mp h).1)
  have hquad : 1 - (s:ℝ) - 2*(s:ℝ)^2 ≤ 1 - sLarge v - 2*(sLarge v)^2 := by
    nlinarith [sq_le_sq' (by linarith : -(s:ℝ) ≤ sLarge v) hs]
  unfold lowerWeight survival quadBonfWeight alphaQ
  rw [if_pos hs₁]
  push_cast
  apply sub_le_sub (mul_le_mul_of_nonneg_left hquad hmul)
  unfold DQ
  change (3551/1001 : ℝ) * (1+2*((large v).card:ℝ)) / _ ≤ _
  rw [show (2:ℝ)*(3/10) = 3/5 by norm_num]
  gcongr

end Erdos883.AnalyticMid
