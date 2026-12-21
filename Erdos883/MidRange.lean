module

public import Erdos883.PeriodBound
public import Erdos883.OrderedHall
public import Erdos883.MidRangeChecks

public section

namespace Erdos883
namespace MidRange
open Finset

private theorem upper_count {n hi x denom u offset : ℕ} (hn : n ≤ hi) (hh : hi ≤ 5000)
    (hd : 0 < denom) {t : ℝ} (ht : t ≤ Real.sqrt ((u : ℝ)/denom)) :
    N_A n (weight x) t ≤
      prefixCount (histogram ((hi+1)/2) (level x denom offset)) (u-offset) := by
  rw [prefixCount_eq _ _ _ (by omega)]
  apply card_le_card_of_injOn (fun v => v/2)
  · intro v hv
    obtain ⟨ho, hw⟩ := mem_filter.mp hv
    obtain ⟨hI, i, rfl⟩ := mem_filter.mp ho
    have := (mem_Icc.mp hI).2
    dsimp only
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    apply Nat.sub_le_sub_right
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 10000000000)).mpr
    have hpos : (0 : ℝ) < denom := by exact_mod_cast hd
    have hsq := (Real.le_sqrt (by unfold weight; positivity) (by positivity)).mp (hw.trans ht)
    have hmul := (le_div_iff₀ hpos).mp hsq
    unfold weight at hmul
    have hreal : (denom : ℝ) * (scaled x ((2*i+1)/2) : ℝ)^2 ≤ (u : ℝ)*10000000000 := by
      linarith
    have hnat : denom * scaled x ((2*i+1)/2)^2 ≤ u*10000000000 := by exact_mod_cast hreal
    omega
  · intro v hv w hw he
    obtain ⟨_, i, rfl⟩ := mem_filter.mp (mem_filter.mp hv).1
    obtain ⟨_, j, rfl⟩ := mem_filter.mp (mem_filter.mp hw).1
    dsimp at he
    omega

private theorem all_cut {lo n j : ℕ} (hlo : 0 < lo) (hn : lo ≤ n) (hj : 1 ≤ j) :
    allThreshold n (n/6) j ≤ Real.sqrt (((lo+2*j-1 : ℕ) : ℝ)/(2*lo : ℕ)) := by
  apply Real.sqrt_le_sqrt
  have hd : 2*(n-threshold n+n/6+j-1) ≤ n+(2*j-1) := by unfold threshold; omega
  have hcross : (n-threshold n+n/6+j-1)*(2*lo) ≤ (lo+2*j-1)*n := calc
    _ = (2*(n-threshold n+n/6+j-1))*lo := by ring
    _ ≤ (n+(2*j-1))*lo := Nat.mul_le_mul_right _ hd
    _ ≤ (lo+(2*j-1))*n := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm n lo]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hn) _
    _ = _ := by congr 1; omega
  change ((n-threshold n+n/6+j-1 : ℕ) : ℝ)/n ≤ _
  apply (div_le_div_iff₀ (by exact_mod_cast (hlo.trans_le hn))
    (by exact_mod_cast (show 0 < 2*lo by omega))).mpr
  exact_mod_cast hcross

end MidRange

open MidRange in
theorem erdos_883_part_i_mid {n : ℕ} (hn1 : 256 ≤ n) (hn2 : n ≤ 5000)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n) (hc : threshold n < A.card)
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k) (hkn : k ≤ n/3+1) :
    k ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  obtain ⟨lo, hi, b, hlo, hln, hnh, hhi, cert⟩ := range_spec hn1 hn2
  let q := lo/2
  have hq : 0 < q := by dsimp [q]; omega
  obtain ⟨hm, checks⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨he, ha⟩ := Bool.and_eq_true_iff.mp checks
  have lower i (hi' : i < (hi+1)/2) :
      33000 ≤ scaled q i ∧ 33000 ≤ scaled lo i := of_decide_eq_true (every_spec hm i hi')
  have evenCount (y : ℕ) (hy : y < b+hi/6) : Ntilde n (weight q) y ≤ y-1 := by
    apply (upper_count (x := q) (denom := q) (offset := 0) (u := y) hnh hhi hq ?_).trans
      (of_decide_eq_true (every_spec he y hy))
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg y) (by exact_mod_cast hq)
    exact_mod_cast (show q ≤ n/2 by dsimp [q]; omega)
  have hz : Ntilde n (weight q) 0 = 0 := by have := evenCount 0 (by omega); omega
  apply odd_cycle_of_G_GA_overlap (by omega) (weight q) (weight lo)
    (pair_bound hnh hhi hq (by dsimp [q]; omega) (fun i h => (lower i h).1))
    (pair_bound hnh hhi (by omega) hln (fun i h => (lower i h).2)) hz _ hA hc hk_odd hk3 hkn
  · have allCount (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ n/6) :
        N_A n (weight lo) (allThreshold n (n/6) j) ≤ b+(j-2) := by
      have h := of_decide_eq_true (every_spec ha (j-1) (by omega))
      have hidx : j-1+1 = j := by omega
      change prefixCount _ (2*(j-1+1)-1) ≤ b+(j-1+1-2) at h
      rw [hidx] at h
      apply (upper_count (offset := lo) hnh hhi (by omega : 0 < 2*lo)
        (all_cut (by omega) hln hj)).trans
      simpa only [show lo+2*j-1-lo = 2*j-1 by omega] using h
    have hb : b_A n (weight lo) ≤ b := by
      apply max_le (by simpa using allCount 1 (by omega) (by omega))
      apply Finset.sup_le
      intro j hj
      obtain ⟨h₂, hm⟩ := Finset.mem_Icc.mp hj
      have := allCount j (by omega) hm
      omega
    have hy : ((b+hi/6 : ℕ) : ℕ∞) ≤ y1 n (weight q) := by
      simp only [y1,hz,lt_self_iff_false,if_false]
      apply le_sInf
      rintro _ ⟨y, ⟨hy₁,hy₂⟩, rfl⟩
      apply Nat.cast_le.mpr
      by_contra! h
      have := evenCount y h
      omega
    cases hfirst : y1 n (weight q) using ENat.recTopCoe with
    | top => simp
    | coe z =>
      rw [hfirst] at hy
      rw [← ENat.natCast_sub]
      have : b+hi/6 ≤ z := by exact_mod_cast hy
      exact_mod_cast (show b_A n (weight lo) ≤ z-n/6 by omega)

end Erdos883
