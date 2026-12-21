module

public import Erdos883.AnalyticMidCommon

@[expose] public section

namespace Erdos883.AnalyticMid
open Finset

def classMultiples (n : ℕ) (S : Finset ℕ) (a : ℕ) :=
  (odds n).filter fun v => small v = S ∧ a ∣ v

private theorem complement_prime {S : Finset ℕ} {p : ℕ} (h : p ∈ Q5 \ S) : p.Prime :=
  (show ∀ p ∈ Q5, Nat.Prime p by decide) p (mem_sdiff.mp h).1

theorem class_injection (n : ℕ) (S : Finset ℕ) {a : ℕ} (ha : 0 < a) :
    (classMultiples n S a).card ≤ coprimeCount (n/a) (insert 2 (Q5 \ S)) := by
  apply card_le_card_of_injOn (fun v => v/a)
  · intro v hv
    obtain ⟨ho, hclass, hd⟩ := mem_filter.mp hv
    obtain ⟨hI, hodd⟩ := mem_filter.mp ho
    obtain ⟨hv₁,hvn⟩ := mem_Icc.mp hI
    have he := Nat.div_mul_cancel hd
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hv₁ hd) ha,
      Nat.div_le_div_right hvn⟩, ?_⟩
    intro p hp hpd
    have hpv : p ∣ v := he ▸ dvd_mul_of_dvd_left hpd _
    rcases mem_insert.mp hp with rfl | hp
    · obtain ⟨i,rfl⟩ := hodd
      omega
    · apply (mem_sdiff.mp hp).2
      rw [← hclass]
      exact mem_inter.mpr ⟨Nat.mem_primeFactors.mpr ⟨complement_prime hp,hpv,by omega⟩,
        (mem_sdiff.mp hp).1⟩
  · intro u hu v hv he
    exact (Nat.div_mul_cancel (mem_filter.mp hu).2.2).symm.trans
      ((congrArg (· * a) he).trans (Nat.div_mul_cancel (mem_filter.mp hv).2.2))

theorem zero_error (n : ℕ) (S : Finset ℕ) {a : ℕ} (ha : 0 < a) :
    ((classMultiples n S a).card : ℚ) ≤ n / (a : ℚ) := by
  apply (le_div_iff₀ (by exact_mod_cast ha)).mpr
  exact_mod_cast (Nat.mul_le_mul_right a ((class_injection n S ha).trans
    (coprimeCount_le _ _))).trans (Nat.div_mul_le_self n a)

def multipleRate (lo : ℕ) (S : Finset ℕ) (a : ℕ) : ℚ :=
  min (1/a) (survival (Q5 \ S)/(2*a)+(38/5)/lo)

theorem class_bound {n lo a : ℕ} (hl : 0 < lo) (hn : lo ≤ n) (ha : 0 < a) (S : Finset ℕ) :
    ((classMultiples n S a).card : ℚ) ≤ multipleRate lo S a * n := by
  let R := Q5 \ S
  let Y := n/a
  have hr : R ⊆ Q5 := sdiff_subset
  have hs : ∀ p ∈ R, Nat.Prime p := fun _ h => complement_prime h
  have h2 : 2 ∉ R := fun h => (by decide : 2 ∉ Q5) (hr h)
  have he := coprimeCount_insert_add Y 2 R Nat.prime_two hs h2
  have d₁ := (abs_le.mp (subsetQ5_discrepancy hr Y)).2
  have d₂ := (abs_le.mp (subsetQ5_discrepancy hr (Y/2))).1
  have hsurv : (survival R : ℝ) = ∏ p ∈ R, (1-1/(p:ℝ)) := by simp [survival]
  rw [← hsurv] at d₁ d₂
  have hnon := prod_one_sub_inv_nonneg hs
  have hone := prod_one_sub_inv_le_one hs
  rw [← hsurv] at hnon hone
  have hhalf : (Y:ℝ) ≤ 2*((Y/2 : ℕ):ℝ)+1 := by exact_mod_cast (show Y ≤ 2*(Y/2)+1 by omega)
  have he' : (coprimeCount Y (insert 2 R):ℝ) + coprimeCount (Y/2) R = coprimeCount Y R := by
    exact_mod_cast he
  have hi : ((classMultiples n S a).card : ℝ) ≤ coprimeCount Y (insert 2 R) := by
    exact_mod_cast class_injection n S ha
  unfold DQ at d₁ d₂
  have hh : ((classMultiples n S a).card : ℝ) ≤ (Y:ℝ)*(survival R:ℝ)/2+38/5 := by
    nlinarith [mul_le_mul_of_nonneg_right hhalf hnon]
  have hhq : ((classMultiples n S a).card : ℚ) ≤ (Y:ℚ)*survival R/2+38/5 := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hh
  have hY : (Y:ℚ) ≤ n/(a:ℚ) := by
    apply (le_div_iff₀ (by exact_mod_cast ha)).mpr
    exact_mod_cast Nat.div_mul_le_self n a
  have hR : 0 ≤ survival R := by exact_mod_cast hnon
  have hL : (0:ℚ) < lo := by exact_mod_cast hl
  have hN : (lo:ℚ) ≤ n := by exact_mod_cast hn
  rw [multipleRate, min_mul_of_nonneg _ _ (Nat.cast_nonneg n)]
  apply le_min
  · simpa [div_eq_mul_inv, mul_comm] using zero_error n S ha
  · change _ ≤ (survival R / (2*a) + (38/5)/lo) * n
    have hfrac : (38/5:ℚ) ≤ (38/5)/lo*n := by
      calc (38/5:ℚ) = (38/5)/(lo:ℚ)*lo := (div_mul_cancel₀ _ hL.ne').symm
           _ ≤ (38/5)/(lo:ℚ)*n := by gcongr
    calc
      _ ≤ (Y:ℚ)*survival R/2+38/5 := hhq
      _ ≤ (n/(a:ℚ))*survival R/2 + ((38/5)/lo)*n := by gcongr
      _ = _ := by ring

end Erdos883.AnalyticMid
