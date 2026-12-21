module

public import Erdos883.AnalyticMidCount

@[expose] public section

namespace Erdos883.AnalyticMid
open Finset

private theorem divisor_pos {S : Finset ℕ} (hS : S ⊆ Q5) : 0 < divisor S :=
  prod_pos (fun p h => (show ∀ x ∈ Q5, 0 < x by decide) p (hS h))

def maxFactors (hi : ℕ) (S : Finset ℕ) (j : ℕ) :=
  ((range 8).filter fun m => divisor S * baseProd j m ≤ hi).sup id

def cutWeight (lo hi : ℕ) (S : Finset ℕ) (j : ℕ) :=
  let m := maxFactors hi S j
  lowerWeight (lo/2) S m (baseSum j m)

theorem cut_sound {lo hi n v j : ℕ} (hv : v ∈ odds n) (hn : n ≤ hi)
    (hh : hi ≤ 1000000000) (hj : j < 22) (hc : ∀ p ∈ large v, basePrime j ≤ p) :
    (cutWeight lo hi (small v) j : ℝ) ≤ quadBonfWeight (lo/2) (3/10) v := by
  obtain ⟨hl,hd,hs⟩ := shape hv (hn.trans hh) hj hc
  let M := maxFactors hi (small v) j
  have hM : (large v).card ≤ M := le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr hl, hd.trans hn⟩)
  have h8 : M < 8 := Nat.lt_succ_of_le (Finset.sup_le fun m hm =>
    Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hm).1))
  have hsum : baseSum j (large v).card ≤ baseSum j M :=
    sum_le_sum_of_subset_of_nonneg (range_mono hM) (fun _ _ _ => by positivity)
  have hhalf : ∀ a : Fin 22, ∀ b : Fin 8, baseSum a b ≤ 1/2 := by decide +kernel
  exact weight_ge hM (hs.trans (by exact_mod_cast hsum)) (hhalf ⟨j,hj⟩ ⟨M,h8⟩)

private theorem prefix_mem {j p : ℕ} (hj : j < 22) (hp : p.Prime)
    (hlo : 17 ≤ p) (hhi : p < basePrime j) : ∃ i < j, basePrime i = p := by
  have hmax : ∀ a : Fin 22, basePrime a ≤ 107 := by decide
  have htest : ∀ a : Fin 22, ∀ b : Fin 107, b.val.Prime → 17 ≤ b.val →
      b.val < basePrime a → ∃ i : Fin a.val, basePrime i = b.val := by decide +kernel
  obtain ⟨i,he⟩ := htest ⟨j,hj⟩ ⟨p,hhi.trans_le (hmax ⟨j,hj⟩)⟩ hp hlo hhi
  exact ⟨i.val,i.isLt,he⟩

def hits (v j : ℕ) := (range j).filter fun i => basePrime i ∈ large v

theorem hits_pos {lo hi n v j : ℕ} (hv : v ∈ odds n) (hn : n ≤ hi) (hh : hi ≤ 1000000000)
    (hj : j < 22) {t : ℝ} (hw : quadBonfWeight (lo/2) (3/10) v ≤ t)
    (ht : t < (cutWeight lo hi (small v) j : ℝ)) : 0 < (hits v j).card := by
  by_contra! h
  apply ht.not_ge
  apply (cut_sound hv hn hh hj ?_).trans hw
  intro p hp
  by_contra! hlt
  obtain ⟨i,hi,he⟩ := prefix_mem hj (large_prime hp) (large_ge (mem_filter.mp hv).2 hp) hlt
  have : (hits v j).Nonempty := ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,he ▸ hp⟩⟩
  exact (not_lt_of_ge h) (card_pos.mpr this)

/-- Centered multiplicative Rankin test, with a constant multiplier on the prime prefix. -/
def moment (r : ℕ) : ℚ := ((1+1/10000000 : ℚ)^r-1)*10000000

def remainder (lo : ℕ) : ℚ := if lo < 50000 then 0 else 1/10000

def prefixRate (lo : ℕ) (S : Finset ℕ) (j : ℕ) : ℚ :=
  (∑ i ∈ range j, multipleRate lo S (divisor S * basePrime i)) + remainder lo / divisor S

theorem prefix_bound {lo n j : ℕ} (hl : 0 < lo) (hn : lo ≤ n) (hj : j < 22)
    {S B : Finset ℕ} (hS : S ⊆ Q5) (hc : ∀ v ∈ B, v ∈ odds n ∧ small v = S)
    (hhit : ∀ v ∈ B, 0 < (hits v j).card) : (B.card : ℚ) ≤ prefixRate lo S j * n := by
  have hd := divisor_pos hS
  have hB : B ⊆ classMultiples n S (divisor S) := by
    intro v hv
    obtain ⟨ho,he⟩ := hc v hv
    exact mem_filter.mpr ⟨ho,he,he ▸ divisor_dvd inter_subset_left⟩
  -- The nonlinear terms are charged once to the zero-error bound for the class divisor.
  let score (v : ℕ) : ℚ := if lo < 50000 then (hits v j).card else moment (hits v j).card
  have htable : ∀ r : Fin 22, 0 < r.val →
      1 ≤ moment r ∧ moment r ≤ r.val + (1/10000:ℚ) := by decide +kernel
  have point v (hv : v ∈ B) :
      1 ≤ score v ∧ score v ≤ (hits v j).card + remainder lo := by
    have hpos := hhit v hv
    have hlt : (hits v j).card < 22 :=
      ((card_filter_le _ _).trans (card_range j).le).trans_lt hj
    by_cases h : lo < 50000
    · simpa [score,remainder,h] using (show (1:ℚ) ≤ (hits v j).card by exact_mod_cast hpos)
    · simpa [score,remainder,h] using htable ⟨_,hlt⟩ hpos
  have hsum : ∑ v ∈ B, (hits v j).card =
      ∑ i ∈ range j, (B.filter fun v => basePrime i ∈ large v).card := by
    simp only [hits, card_eq_sum_ones, sum_filter, sum_comm (s := B) (t := range j)]
  have hterms (i : ℕ) (hi : i ∈ range j) :
      ((B.filter fun v => basePrime i ∈ large v).card : ℚ) ≤
        multipleRate lo S (divisor S * basePrime i) * n := by
    have hip : ∀ a : Fin 22, 0 < basePrime a := by decide
    apply le_trans _ (class_bound hl hn (Nat.mul_pos hd (hip ⟨i,(mem_range.mp hi).trans hj⟩)) S)
    apply Nat.cast_le.mpr <| card_le_card ?_
    intro v hv
    obtain ⟨hv,hp⟩ := mem_filter.mp hv
    obtain ⟨ho,he⟩ := hc v hv
    have hdiv := split_dvd (singleton_subset_iff.mpr hp)
    exact mem_filter.mpr ⟨ho,he,by simpa [he,divisor] using hdiv⟩
  have rem_nonneg : 0 ≤ remainder lo := by unfold remainder; split <;> norm_num
  have hzero := (Nat.cast_le (α := ℚ)).mpr (card_le_card hB) |>.trans (zero_error n S hd)
  calc
    (B.card : ℚ) = ∑ _v ∈ B, (1:ℚ) := by simp
    _ ≤ ∑ v ∈ B, score v := sum_le_sum (fun v hv => (point v hv).1)
    _ ≤ ∑ v ∈ B, ((hits v j).card + remainder lo) := sum_le_sum (fun v hv => (point v hv).2)
    _ = (∑ i ∈ range j, ((B.filter fun v => basePrime i ∈ large v).card : ℚ))
        + B.card * remainder lo := by rw [sum_add_distrib]; simp [← Nat.cast_sum,hsum]
    _ ≤ (∑ i ∈ range j, multipleRate lo S (divisor S * basePrime i)*n) +
        (n/divisor S)*remainder lo := add_le_add (sum_le_sum hterms)
          (mul_le_mul_of_nonneg_right hzero rem_nonneg)
    _ = _ := by rw [← sum_mul]; unfold prefixRate; ring

end Erdos883.AnalyticMid
