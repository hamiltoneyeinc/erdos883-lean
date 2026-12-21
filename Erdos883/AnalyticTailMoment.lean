module

public import Erdos883.PeriodBound
public import Erdos883.OrderedHall

@[expose] public section

/-! Expand a finite Euler product over squarefree divisors. Each divisor has
at most floor(n/d) positive multiples, with no rounding error in the upper bound. -/

namespace Erdos883.AnalyticTail
open Finset

def primesFrom (a n : ℕ) := (Icc a n).filter Nat.Prime

noncomputable def gain (s p : ℕ) : ℝ := ((p:ℝ)/(p-1))^s - 1

theorem gain_nonneg (s : ℕ) {p : ℕ} (hp : 2 ≤ p) : 0 ≤ gain s p := by
  have : (2:ℝ) ≤ p := by exact_mod_cast hp
  exact sub_nonneg.mpr (one_le_pow₀ ((le_div_iff₀ (by linarith)).mpr (by linarith)))

def divisor (T : Finset ℕ) := ∏ p ∈ T, p

theorem divisor_count {n : ℕ} {V : Finset ℕ} (hV : V ⊆ Icc 1 n) (d : ℕ) :
    (((V.filter (d ∣ ·)).card : ℕ) : ℝ) ≤ n / (d:ℝ) := by
  refine le_trans ?_ Nat.cast_div_le
  apply Nat.cast_le.mpr
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  apply card_le_card
  intro v hv
  obtain ⟨hi,hd⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨mem_Ioc.mpr (mem_Icc.mp (hV hi)),hd⟩

theorem expand_moment (V P : Finset ℕ) (g : ℕ → ℝ) :
    ∑ v ∈ V, ∏ p ∈ P ∩ v.primeFactors, (1 + g p) =
      ∑ T ∈ P.powerset, (∏ p ∈ T, g p) * ((V.filter (T ⊆ ·.primeFactors)).card : ℝ) := by
  classical
  have h (v : ℕ) : (P ∩ v.primeFactors).powerset =
      P.powerset.filter (· ⊆ v.primeFactors) := by
    ext T
    simp [subset_inter_iff]
  simp_rw [prod_one_add,h,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro T _
  rw [← sum_filter]
  simp [mul_comm]

theorem coarse_moment {n : ℕ} {V : Finset ℕ} (hV : V ⊆ Icc 1 n)
    {P : Finset ℕ} (g : ℕ → ℝ) (hg : ∀ p ∈ P, 0 ≤ g p) :
    ∑ v ∈ V, ∏ p ∈ P ∩ v.primeFactors, (1 + g p) ≤
      n * ∏ p ∈ P, (1 + g p / p) := by
  rw [expand_moment,prod_one_add,mul_sum]
  apply sum_le_sum
  intro T hT
  have hsub := mem_powerset.mp hT
  have hs : V.filter (T ⊆ ·.primeFactors) ⊆ V.filter (divisor T ∣ ·) := by
    intro v hv
    obtain ⟨hi,hp⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hi,(prod_dvd_prod_of_subset _ _ id hp).trans (Nat.prod_primeFactors_dvd _)⟩
  have hcount := (Nat.cast_le (α := ℝ)).mpr (card_le_card hs) |>.trans (divisor_count hV _)
  have hmul := mul_le_mul_of_nonneg_left hcount (prod_nonneg fun p hp => hg p (hsub hp))
  rw [prod_div_distrib,← Nat.cast_prod]
  simpa [divisor,div_eq_mul_inv,mul_left_comm,mul_comm,mul_assoc] using hmul

private theorem odds_factors {n v : ℕ} (hv : v ∈ odds n) :
    v.primeFactors ⊆ primesFrom 3 n := by
  obtain ⟨hi,ho⟩ := mem_filter.mp hv
  intro p hp
  obtain ⟨hprime,hd,hv0⟩ := Nat.mem_primeFactors.mp hp
  have h2 : p ≠ 2 := by rintro rfl; exact ho.not_two_dvd_nat hd
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by have := hprime.two_le; omega,
    (Nat.le_of_dvd (by omega) hd).trans (mem_Icc.mp hi).2⟩,hprime⟩

theorem inverse_factors {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) (s : ℕ) :
    (∏ p ∈ S, (1-1/(p:ℝ)))⁻¹ ^ s = ∏ p ∈ S, (1 + gain s p) := by
  rw [← prod_inv_distrib,← prod_pow]
  apply prod_congr rfl
  intro p hp
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast (hs p hp).pos
  have he : (1 - 1/(p:ℝ))⁻¹ = (p:ℝ)/(p-1) := by
    rw [show 1 - 1/(p:ℝ) = (p-1)/p by field_simp, inv_div]
  rw [he,gain]
  ring

theorem rankin_four {n : ℕ} (t : ℝ) :
    (N_A n rho t : ℝ) ≤ t^4 * (n * ∏ p ∈ primesFrom 3 n, (1 + gain 4 p / p)) := by
  classical
  let V := (odds n).filter (rho · ≤ t)
  have hV : V ⊆ Icc 1 n := (filter_subset _ _).trans (filter_subset _ _)
  have hm := coarse_moment hV (P := primesFrom 3 n) (gain 4)
    (fun p hp => gain_nonneg _ (mem_filter.mp hp).2.two_le)
  calc
    _ = ∑ _v ∈ V, (1:ℝ) := by simp [V,N_A]
    _ ≤ ∑ v ∈ V, t^4 * ∏ p ∈ primesFrom 3 n ∩ v.primeFactors, (1 + gain 4 p) := by
      apply sum_le_sum
      intro v hv
      have h₀ := (mem_Icc.mp (hV hv)).1
      rw [inter_eq_right.mpr (odds_factors (mem_filter.mp hv).1),
        ← inverse_factors (fun _ hp => Nat.prime_of_mem_primeFactors hp),← rho_eq_prod h₀,← mul_pow]
      apply one_le_pow₀
      rw [← div_eq_mul_inv,le_div_iff₀ (rho_pos h₀),one_mul]
      exact (mem_filter.mp hv).2
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hm (by positivity)

end Erdos883.AnalyticTail
