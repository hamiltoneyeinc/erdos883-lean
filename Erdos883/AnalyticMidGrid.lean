module

public import Erdos883.AnalyticMidDivisors

@[expose] public section

namespace Erdos883.AnalyticMid
open Finset

/-- Find a candidate prime prefix. Its weight is checked again by the caller. -/
def search (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, b => b
  | k+1, a, b =>
    let m := (a+b)/2
    if test m then search test k a m else search test k (m+1) b

def candidate (lo hi u : ℕ) (S : Finset ℕ) : ℕ :=
  let t := (u : ℚ)/1000
  if survival S ≤ t then 22 else search (fun j => decide (t < cutWeight lo hi S j)) 5 0 22

def rowRate (lo hi u : ℕ) (S : Finset ℕ) : ℚ :=
  let t := (u : ℚ)/1000
  let cap := multipleRate lo S (divisor S)
  let j := candidate lo hi u S
  if j < 22 ∧ t < cutWeight lo hi S j then min cap (prefixRate lo S j) else cap

def totalRate (lo hi u : ℕ) : ℚ := ∑ S ∈ Q5.powerset, rowRate lo hi u S

theorem rate_sound {lo hi n u : ℕ} (hl : 0 < lo) (hln : lo ≤ n) (hnh : n ≤ hi)
    (hh : hi ≤ 1000000000) {t : ℝ} (ht : t ≤ u/1000) :
    (N_A n (quadBonfWeight (lo/2) (3/10)) t : ℝ) ≤ (totalRate lo hi u : ℝ)*n := by
  classical
  let B := (odds n).filter (fun v => quadBonfWeight (lo/2) (3/10) v ≤ t)
  have hr (S : Finset ℕ) (hs : S ∈ Q5.powerset) :
      ((B.filter (fun v => small v = S)).card : ℚ) ≤ rowRate lo hi u S * n := by
    let C := B.filter (fun v => small v = S)
    have hc v (h : v ∈ C) := mem_filter.mp h
    have hS := mem_powerset.mp hs
    have hd : 0 < divisor S := prod_pos (fun p h => (show ∀ x ∈ Q5, 0 < x by decide) p (hS h))
    have hcap : (C.card : ℚ) ≤ multipleRate lo S (divisor S) * n := by
      apply le_trans _ (class_bound hl hln hd S)
      apply Nat.cast_le.mpr <| card_le_card ?_
      intro v hv
      obtain ⟨hb,he⟩ := hc v hv
      exact mem_filter.mpr ⟨(mem_filter.mp hb).1,he,he ▸ divisor_dvd inter_subset_left⟩
    unfold rowRate
    dsimp only
    split
    next h =>
      rw [min_mul_of_nonneg _ _ (Nat.cast_nonneg n)]
      refine le_min hcap (prefix_bound hl hln h.1 hS (fun v hv =>
        ⟨(mem_filter.mp (hc v hv).1).1,(hc v hv).2⟩) ?_)
      intro v hv
      obtain ⟨hb,he⟩ := hc v hv
      obtain ⟨ho,hw⟩ := mem_filter.mp hb
      apply hits_pos ho hnh hh h.1 hw
      rw [he]
      apply ht.trans_lt
      simpa using (Rat.cast_lt (K := ℝ)).mpr h.2
    next => exact hcap
  have he := card_eq_sum_card_fiberwise (s := B) (t := Q5.powerset)
    (f := small) (fun v _ => mem_powerset.mpr (small_sub v))
  have hq : (B.card : ℚ) ≤ totalRate lo hi u * n := by
    rw [he,Nat.cast_sum,totalRate,sum_mul]
    exact sum_le_sum hr
  simpa [B,N_A] using (Rat.cast_le (K := ℝ)).mpr hq

def gridCheck (lo hi : ℕ) : ℕ → List ℕ → Bool
  | a, [] => decide (900 ≤ a)
  | a, u::us =>
    let z := ((a:ℚ)/1000)^2
    let rate := totalRate lo hi u
    decide (rate ≤ z/2 - 1/lo ∧ rate ≤ 237/1000 + max 0 (z-1/2) - 3/lo) &&
      gridCheck lo hi u us

def blockCheck (lo hi : ℕ) (grid : List ℕ) : Bool :=
  decide (∀ S ∈ Q5.powerset, 3/10 < cutWeight lo hi S 0) && gridCheck lo hi 300 grid

theorem grid_spec {lo hi a : ℕ} {grid : List ℕ} (hg : gridCheck lo hi a grid = true)
    {t : ℝ} (ha : (a:ℝ)/1000 < t) (ht : t ≤ 9/10) :
    ∃ p u : ℕ, (p:ℝ)/1000 < t ∧ t ≤ u/1000 ∧
      (totalRate lo hi u : ℝ) ≤ ((p:ℝ)/1000)^2/2 - 1/lo ∧
      (totalRate lo hi u : ℝ) ≤ 237/1000 + max 0 (((p:ℝ)/1000)^2-1/2) - 3/lo := by
  induction grid generalizing a with
  | nil =>
    have hh : 900 ≤ a := of_decide_eq_true hg
    have hh' : (900 : ℝ) ≤ a := by exact_mod_cast hh
    linarith
  | cons u us ih =>
    obtain ⟨h,hs⟩ := Bool.and_eq_true_iff.mp hg
    by_cases htu : t ≤ u/1000
    · obtain ⟨he,hall⟩ := of_decide_eq_true h
      refine ⟨a,u,ha,htu,?_,?_⟩
      · simpa using (Rat.cast_le (K := ℝ)).mpr he
      · simpa using (Rat.cast_le (K := ℝ)).mpr hall
    · exact ih hs (lt_of_not_ge htu)

end Erdos883.AnalyticMid
