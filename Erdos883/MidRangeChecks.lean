module

public import Erdos883.MidRangeWeights
public import Erdos883.MidRangeHistogram

@[expose] public section

namespace Erdos883.MidRange

/-- First integral cutoff that can include this vertex, measured from `offset`. -/
def level (x denom offset i : ℕ) :=
  (denom * scaled x i ^ 2 + 9999999999) / 10000000000 - offset

/-- Certify that b bounds the all-vertex count after discards and that the
first failure of the even-connector count occurs at or above b + hi/6. -/
def blockCheck (lo hi b : ℕ) : Bool :=
  let m := (hi+1)/2
  let q := lo/2
  let e := histogram m (level q q 0)
  let a := histogram m (level lo (2*lo) lo)
  every (fun i => decide (33000 ≤ scaled q i ∧ 33000 ≤ scaled lo i)) m &&
    (every (fun y => decide (prefixCount e y ≤ y-1)) (b+hi/6) &&
     every (fun i => decide (prefixCount a (2*(i+1)-1) ≤ b+(i+1-2))) (hi/6))

private def checkRanges (lo : ℕ) : List (ℕ × ℕ) → Bool
  | [] => decide (5000 < lo)
  | (hi,b)::rest => decide (lo ≤ hi ∧ hi ≤ 5000) && blockCheck lo hi b && checkRanges (hi+1) rest

private theorem findRange {n : ℕ} (hn : n ≤ 5000) (rs : List (ℕ × ℕ))
    (lo : ℕ) (hl : lo ≤ n) (h : checkRanges lo rs = true) :
    ∃ L H b, lo ≤ L ∧ L ≤ n ∧ n ≤ H ∧ H ≤ 5000 ∧ blockCheck L H b = true := by
  induction rs generalizing lo with
  | nil => simp [checkRanges] at h; omega
  | cons r rs ih =>
    rcases r with ⟨hi,b⟩
    obtain ⟨hh, ht⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨he, hb⟩ := Bool.and_eq_true_iff.mp hh
    obtain ⟨hstart, hend⟩ := of_decide_eq_true he
    by_cases hle : n ≤ hi
    · exact ⟨lo, hi, b, le_rfl, hl, hle, hend, hb⟩
    · obtain ⟨L,H,b,hL,hrest⟩ := ih (hi+1) (by omega) ht
      exact ⟨L,H,b,by omega,hrest⟩

private def ranges : List (ℕ × ℕ) :=
  [(257,54), (258,53), (260,53), (264,54), (266,54), (272,55), (278,56), (286,57),
   (296,58), (304,59), (314,60), (326,61), (338,62), (356,65), (384,69), (416,75),
   (454,82), (500,88), (552,97), (620,109), (704,124), (802,142), (924,164),
   (1076,192), (1260,227), (1500,271), (1804,328), (2188,401), (2684,492),
   (3344,610), (4226,764), (5000,900)]

private theorem checked : checkRanges 256 ranges = true := by decide +kernel

theorem range_spec {n : ℕ} (hl : 256 ≤ n) (hh : n ≤ 5000) :
    ∃ lo hi b, 256 ≤ lo ∧ lo ≤ n ∧ n ≤ hi ∧ hi ≤ 5000 ∧ blockCheck lo hi b = true :=
  findRange hh ranges 256 hl checked

end Erdos883.MidRange
