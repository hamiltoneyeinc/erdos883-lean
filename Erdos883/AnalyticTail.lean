module

public import Erdos883.AnalyticTailWeights
public import Erdos883.AnalyticTailGrid

public section

/-! The even-connector count stays below its index through the cutoff 9/10.
The all-connector count supplies the complementary bound on missing evens. -/

namespace Erdos883
namespace AnalyticTail
open Finset

private theorem grid_cell {x : ℝ} {a b : ℕ} (hab : a < b) (ha : a ≤ x) (hb : x ≤ b) :
    ∃ i : ℕ, a ≤ i ∧ i < b ∧ i ≤ x ∧ x ≤ i+1 := by
  have hx : 0 ≤ x := (Nat.cast_nonneg a).trans ha
  have hfloor := Nat.floor_le hx
  have hf := Nat.le_floor ha
  by_cases h : ⌊x⌋₊ < b
  · exact ⟨_,hf,h,hfloor,(Nat.lt_floor_add_one x).le⟩
  · refine ⟨b-1,by omega,by omega,?_,?_⟩
    · exact (Nat.cast_le.mpr (by omega : b-1 ≤ ⌊x⌋₊)).trans hfloor
    · simpa [Nat.cast_sub (show 1 ≤ b by omega)] using hb

private theorem even_zero {n : ℕ} (hn : 1000000000 ≤ n) : Ntilde n (wt (n/2)) 0 = 0 := by
  change ((odds n).filter (fun v => wt (n/2) v ≤ Real.sqrt ((0:ℕ)/((n/2:ℕ):ℝ)))).card = 0
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro v hv
  have hw := (weight_bounds hn hv).1
  have hr := rho_pos (mem_Icc.mp (mem_filter.mp hv).1).1
  simp only [Nat.cast_zero,zero_div,Real.sqrt_zero]
  linarith

private theorem even_low {n : ℕ} (hn : 1000000000 ≤ n) {t : ℝ} (ht : 0 ≤ t) (hlo : t ≤ 3/10) :
    (N_A n (wt (n/2)) t : ℝ) ≤ (86/100) * (t^2 * ((n/2:ℕ):ℝ)) := by
  let u := 1000/971*t
  have hs : N_A n (wt (n/2)) t ≤ N_A n rho u := by
    apply card_le_card
    intro v hv
    obtain ⟨ho,hw⟩ := mem_filter.mp hv
    refine mem_filter.mpr ⟨ho,?_⟩
    dsimp [u]
    linarith [(weight_bounds hn ho).1]
  have hq : (n:ℝ) ≤ 2001/1000*((n/2:ℕ):ℝ) := by
    have h : 1000*n ≤ 2001*(n/2) := by omega
    have : (1000:ℝ)*n ≤ 2001*((n/2:ℕ):ℝ) := by exact_mod_cast h
    linarith
  have ht2 : t^2 ≤ 9/100 := by nlinarith [mul_self_le_mul_self ht hlo]
  calc
    _ ≤ _ := Nat.cast_le.mpr hs
    _ ≤ _ := rankin_four u
    _ ≤ u^4 * (n * (42/10:ℝ)) := by
      gcongr; exact euler_four (by omega)
    _ = ((1000/971:ℝ)^4 * (42/10)) * t^2 * (t^2 * n) := by dsimp [u]; ring
    _ ≤ ((1000/971:ℝ)^4 * (42/10)) * (9/100) * (t^2 * (2001/1000*((n/2:ℕ):ℝ))) := by gcongr
    _ ≤ _ := by
      have h := mul_nonneg (sq_nonneg t) (Nat.cast_nonneg (α := ℝ) (n/2))
      nlinarith only [h]

private theorem even_count {n y : ℕ} (hn : 1000000000 ≤ n) (hy : 0 < y)
    (hcut : Real.sqrt ((y:ℝ)/((n/2:ℕ):ℝ)) ≤ 9/10) : Ntilde n (wt (n/2)) y < y := by
  let t := Real.sqrt ((y:ℝ)/((n/2:ℕ):ℝ))
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hq : (0:ℝ) < (n/2:ℕ) := by exact_mod_cast (show 0 < n/2 by omega)
  have hty : t^2 * ((n/2:ℕ):ℝ) = y := by
    dsimp [t]
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ hq.ne']
  change N_A n (wt (n/2)) t < y
  apply (Nat.cast_lt (α := ℝ)).mp
  by_cases low : t ≤ 3/10
  · have h := even_low hn ht low
    rw [hty] at h
    linarith [(Nat.cast_pos (α := ℝ)).mpr hy]
  · obtain ⟨j,hj,hj',hl,hu⟩ := grid_cell (x := 100*t) (a := 30) (b := 90)
      (by decide) (by norm_num; linarith) (by change t ≤ _ at hcut; norm_num; linarith)
    let i : Fin 60 := ⟨j-30,by omega⟩
    have hi : (i.val:ℝ) = (j:ℝ)-30 := by dsimp [i]; rw [Nat.cast_sub hj]; norm_num
    have hlow : (evenLo i : ℝ) ≤ t := by unfold evenLo; push_cast; linarith
    have hhi : t ≤ (evenHi i : ℝ) := by unfold evenHi; push_cast; linarith
    let V := (odds n).filter (wt (n/2) · ≤ t)
    have hd := distribution hn (V := V) (filter_subset _ _) (evenHi i + 91/10000) (by
      intro v hv
      obtain ⟨ho,hw⟩ := mem_filter.mp hv
      push_cast
      linarith [(weight_bounds hn ho).2.1])
    have hg : (bound (evenHi i + 91/10000) : ℝ) ≤ (4999/10000) * (evenLo i : ℝ)^2 := by
      simpa only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_mul] using
        (Rat.cast_le (K := ℝ)).mpr (even_grid i)
    have hepos : 0 ≤ (evenLo i : ℝ) := by unfold evenLo; push_cast; positivity
    have hn' : 4999*(n:ℝ) < 10000*((n/2:ℕ):ℝ) := by
      exact_mod_cast (show 4999*n < 10000*(n/2) by omega)
    have htpos : 0 < t^2 := by positivity [show 0 < t by linarith]
    calc
      (V.card:ℝ) ≤ _ := hd
      _ ≤ n * ((4999/10000:ℝ) * t^2) := by
        apply mul_le_mul_of_nonneg_left (hg.trans ?_) (Nat.cast_nonneg n)
        gcongr
      _ < _ := by
        rw [← hty]
        nlinarith only [mul_lt_mul_of_pos_right hn' htpos]

private theorem all_count {n j : ℕ} (hn : 1000000000 ≤ n) (hj : 1 ≤ j) (hjm : j ≤ n/6) :
    N_A n (wt n) (allThreshold n (n/6) j) ≤ 237*n/1000 + (j-2) := by
  let x := 240*(j:ℝ)/(n:ℝ)
  have hnR : (1000000000:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0:ℝ) < n := by linarith
  have hx : x ≤ 40 := by
    apply (div_le_iff₀ hn₀).mpr
    exact_mod_cast (show 240*j ≤ 40*n by omega)
  obtain ⟨i,_,hi,hl,hu⟩ := grid_cell (x := x) (a := 0) (b := 40)
    (by decide) (by rw [Nat.cast_zero]; dsimp [x]; positivity) hx
  have hlo := (le_div_iff₀ hn₀).mp hl
  have hhi := (div_le_iff₀ hn₀).mp hu
  obtain ⟨hc₁,hc₂⟩ := all_grid ⟨i,hi⟩
  have hs : (1/2:ℝ) + ((i:ℝ)+1)/240 ≤ (allHi i:ℝ)^2 := by
    simpa only [Rat.cast_add,Rat.cast_one,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_pow]
      using (Rat.cast_le (K := ℝ)).mpr hc₁
  have hg : (bound (allHi i+65/10000):ℝ) ≤ 236/1000 + (i:ℝ)/240 := by
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast]
      using (Rat.cast_le (K := ℝ)).mpr hc₂
  have hcut : allThreshold n (n/6) j ≤ (allHi i:ℝ) := by
    apply (Real.sqrt_le_left (by unfold allHi; push_cast; positivity)).mpr
    apply le_trans _ hs
    apply (div_le_iff₀ hn₀).mpr
    have h : 2*(n-threshold n+n/6+j-1) ≤ n+2*j := by unfold threshold; omega
    have h' : (2:ℝ)*((n-threshold n+n/6+j-1:ℕ):ℝ) ≤ n+2*(j:ℝ) := by exact_mod_cast h
    linarith only [h',hhi]
  let V := (odds n).filter (wt n · ≤ allThreshold n (n/6) j)
  have hd := distribution hn (V := V) (filter_subset _ _) (allHi i+65/10000) (by
    intro v hv
    obtain ⟨ho,hw⟩ := mem_filter.mp hv
    push_cast
    linarith [(weight_bounds hn ho).2.2])
  have hle := hd.trans (mul_le_mul_of_nonneg_left hg hn₀.le)
  have h : 1000*V.card ≤ 236*n + 1000*j := by
    have : 1000*(V.card:ℝ) ≤ 236*n + 1000*(j:ℝ) := by linarith only [hle,hlo]
    exact_mod_cast this
  change V.card ≤ _
  omega

private theorem overlap {n : ℕ} (hn : 1000000000 ≤ n) (hz : Ntilde n (wt (n/2)) 0 = 0) :
    (b_A n (wt n) : ℕ∞) ≤ y1 n (wt (n/2)) - ↑(n/6) := by
  let b := 237*n/1000
  have hb : b_A n (wt n) ≤ b := by
    apply max_le (by simpa using all_count hn (j := 1) le_rfl (by omega))
    apply Finset.sup_le
    intro j hj
    obtain ⟨hj,hjm⟩ := mem_Icc.mp hj
    have := all_count hn (by omega : 1 ≤ j) hjm
    dsimp [b]
    omega
  have hy : (((81*(n/2)+99)/100:ℕ):ℕ∞) ≤ y1 n (wt (n/2)) := by
    simp only [y1,hz,lt_self_iff_false,if_false]
    apply le_sInf
    rintro _ ⟨y,⟨hy,hfail⟩,rfl⟩
    apply Nat.cast_le.mpr
    by_contra! h
    apply (even_count hn hy _).not_ge hfail
    apply (Real.sqrt_le_left (by norm_num : (0:ℝ) ≤ 9/10)).mpr
    apply (div_le_iff₀ (by exact_mod_cast (show 0 < n/2 by omega))).mpr
    have hnat : 100*y ≤ 81*(n/2) := by omega
    have : 100*(y:ℝ) ≤ 81*((n/2:ℕ):ℝ) := by exact_mod_cast hnat
    linarith
  cases hfirst : y1 n (wt (n/2)) using ENat.recTopCoe with
  | top => simp
  | coe z =>
    rw [hfirst] at hy
    rw [← ENat.natCast_sub]
    have hceil : (81*(n/2)+99)/100 ≤ z := by exact_mod_cast hy
    have : b+n/6 ≤ z := by dsimp [b]; omega
    exact_mod_cast (show b_A n (wt n) ≤ z-n/6 by omega)

end AnalyticTail

open AnalyticTail in
theorem erdos_883_part_i_tail {n : ℕ} (hn : 1000000000 ≤ n)
    {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 n) (hc : threshold n < A.card)
    {k : ℕ} (hk_odd : Odd k) (hk3 : 3 ≤ k) (hkn : k ≤ n/3 + 1) :
    k ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths :=
  odd_cycle_of_G_GA_overlap (by omega) (wt (n/2)) (wt n)
    (pair_bound (by omega)) (pair_bound (by omega)) (even_zero hn)
    (overlap hn (even_zero hn)) hA hc hk_odd hk3 hkn

end Erdos883
