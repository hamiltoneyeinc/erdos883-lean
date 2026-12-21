module

public import Erdos883.AnalyticMidChecks

public section

namespace Erdos883
namespace AnalyticMid
open Finset

private theorem pair_bound {n x q : ℕ} (hx : 0 < x) (hxq : x ≤ q)
    (hmin : ∀ v ∈ odds n, 3/10 < quadBonfWeight x (3/10) v) :
    weightPairBound n q (quadBonfWeight x (3/10)) := by
  intro u hu v hv _ t ht htu htv
  have mono (z : ℕ) : quadBonfWeight x (3/10) z ≤ quadBonfWeight q (3/10) z := by
    unfold quadBonfWeight DQ
    apply sub_le_sub_left
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    gcongr
  have h := quad_bonferroni_pair_bound_Q5 (mem_Icc.mp (mem_filter.mp hu).1).1
    (mem_Icc.mp (mem_filter.mp hv).1).1 (hx.trans_le hxq) (by norm_num : (0:ℝ) < 3/10)
    (le_max_right t (3/10)) ((max_le htu (hmin u hu).le).trans (mono u))
    ((max_le htv (hmin v hv).le).trans (mono v))
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ht (le_max_left t (3/10)) 2) (Nat.cast_nonneg q)) h

private theorem cutoff_bound {d q : ℕ} (hq : 0 < q) (h : 100*d ≤ 81*q) :
    Real.sqrt ((d:ℝ)/q) ≤ 9/10 := by
  apply (Real.sqrt_le_left (by norm_num)).mpr
  apply (div_le_iff₀ (by exact_mod_cast hq)).mpr
  have : (100:ℝ)*d ≤ 81*q := by exact_mod_cast h
  linarith

end AnalyticMid

open Finset AnalyticMid in
theorem erdos_883_part_i_analytic_mid {n : ℕ} (hn1 : 5000 ≤ n) (hn2 : n ≤ 1000000000)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n) (hc : threshold n < A.card)
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k) (hkn : k ≤ n/3+1) :
    k ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  obtain ⟨lo,hi,grid,hlo,hln,hnh,hhi,check⟩ := blocks hn1 hn2
  obtain ⟨hm,hgrid⟩ := Bool.and_eq_true_iff.mp check
  let w := quadBonfWeight (lo/2) (3/10)
  let b := 237*n/1000
  have hmin v (hv : v ∈ odds n) : 3/10 < w v := by
    have h := of_decide_eq_true hm (small v) (mem_powerset.mpr (small_sub v))
    have h' : (3:ℝ)/10 < (cutWeight lo hi (small v) 0 : ℝ) := by
      simpa using (Rat.cast_lt (K := ℝ)).mpr h
    exact h'.trans_le (cut_sound hv hnh hhi (by decide)
      (fun p hp => large_ge (mem_filter.mp hv).2 hp))
  have low {t : ℝ} (ht : t ≤ 3/10) : N_A n w t = 0 := by
    apply card_eq_zero.mpr <| eq_empty_iff_forall_notMem.mpr ?_
    intro v hv
    obtain ⟨ho,hw⟩ := mem_filter.mp hv
    exact (hmin v ho).not_ge (hw.trans ht)
  have hnR : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have envelope {t : ℝ} (hl : 3/10 < t) (ht : t ≤ 9/10) :
      (N_A n w t : ℝ) ≤ t^2/2*n-1 ∧
      (N_A n w t : ℝ) ≤ (237/1000+max 0 (t^2-1/2))*n-3 := by
    obtain ⟨p,u,hp,hu,he,ha⟩ := grid_spec hgrid (by norm_num; linarith : (300:ℝ)/1000 < t) ht
    have hcount := rate_sound (by omega : 0 < lo) hln hnh hhi hu
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (p:ℝ)/1000) hp.le 2
    have scale (c : ℝ) (hc : 0 ≤ c) : c ≤ c/(lo:ℝ)*n := by
      calc c = c/(lo:ℝ)*lo := (div_mul_cancel₀ _ (by positivity)).symm
           _ ≤ c/(lo:ℝ)*n := by gcongr
    constructor
    · apply hcount.trans
      have h := mul_le_mul_of_nonneg_right he hnR.le
      rw [sub_mul] at h
      exact h.trans (sub_le_sub (by gcongr) (scale 1 (by norm_num)))
    · apply hcount.trans
      have h := mul_le_mul_of_nonneg_right ha hnR.le
      rw [sub_mul] at h
      exact h.trans (sub_le_sub (by gcongr) (scale 3 (by norm_num)))
  have evenCount (y : ℕ) (hy : y < b+n/6) : Ntilde n w y ≤ y-1 := by
    let q := n/2
    let t := Real.sqrt ((y:ℝ)/q)
    change N_A n w t ≤ y-1
    by_cases h : t ≤ 3/10
    · rw [low h]; omega
    have hq : 0 < q := by dsimp [q]; omega
    have ht : t ≤ 9/10 := cutoff_bound hq (by dsimp [b] at hy; dsimp [q]; omega)
    have he := (envelope (lt_of_not_ge h) ht).1
    have hid : t^2*(q:ℝ) = y := by
      rw [show t^2 = (y:ℝ)/q from Real.sq_sqrt (by positivity), div_mul_cancel₀]
      exact_mod_cast hq.ne'
    have hN : (n:ℝ) ≤ 2*q+1 := by exact_mod_cast (show n ≤ 2*q+1 by dsimp [q]; omega)
    have hs := mul_le_mul_of_nonneg_left hN (sq_nonneg t)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2
    have : (N_A n w t : ℝ) < y := by nlinarith
    exact Nat.le_pred_of_lt (by exact_mod_cast this)
  have allCount (j : ℕ) (hj : 1 ≤ j) (hjm : j ≤ n/6) :
      N_A n w (allThreshold n (n/6) j) ≤ b+(j-2) := by
    let d := n-threshold n+n/6+j-1
    let t := Real.sqrt ((d:ℝ)/n)
    change N_A n w t ≤ _
    by_cases h : t ≤ 3/10
    · rw [low h]; omega
    have hd : 2*d ≤ n+2*j := by dsimp [d,threshold]; omega
    have ht : t ≤ 9/10 := cutoff_bound (by omega) (by omega)
    have ha := (envelope (lt_of_not_ge h) ht).2
    have hid : t^2*(n:ℝ) = d := by
      rw [show t^2 = (d:ℝ)/n from Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hnR.ne']
    have hd' : (2:ℝ)*d ≤ n+2*j := by exact_mod_cast hd
    have hmax : max 0 (t^2-1/2)*(n:ℝ) ≤ j := by
      rw [max_mul_of_nonneg _ _ hnR.le]
      exact max_le (by simp) (by linarith)
    have hb : (237:ℝ)*n < 1000*(b+1) := by
      exact_mod_cast (show 237*n < 1000*(b+1) by dsimp [b]; omega)
    have : (N_A n w t : ℝ)+2 ≤ b+j := by linarith
    have : N_A n w t + 2 ≤ b+j := by exact_mod_cast this
    omega
  have hz : Ntilde n w 0 = 0 := by have := evenCount 0 (by omega); omega
  apply odd_cycle_of_G_GA_overlap (by omega) w w
    (pair_bound (by omega) (by omega) hmin) (pair_bound (by omega) (by omega) hmin) hz _
    hA hc hk_odd hk3 hkn
  have hb : b_A n w ≤ b := by
    apply max_le (by simpa using allCount 1 (by omega) (by omega))
    apply Finset.sup_le
    intro j hj
    obtain ⟨hj,hjm⟩ := mem_Icc.mp hj
    have := allCount j (by omega) hjm
    omega
  have hy : ((b+n/6 : ℕ) : ℕ∞) ≤ y1 n w := by
    simp only [y1,hz,lt_self_iff_false,if_false]
    apply le_sInf
    rintro _ ⟨y,⟨hy₁,hy₂⟩,rfl⟩
    apply Nat.cast_le.mpr
    by_contra! h
    have := evenCount y h
    omega
  cases he : y1 n w using ENat.recTopCoe with
  | top => simp
  | coe z =>
    rw [he] at hy
    rw [← ENat.natCast_sub]
    have : b+n/6 ≤ z := by exact_mod_cast hy
    exact_mod_cast (show b_A n w ≤ z-n/6 by omega)

end Erdos883
