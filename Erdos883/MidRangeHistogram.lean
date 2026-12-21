module

public import Erdos883.OrderedHall

@[expose] public section

namespace Erdos883.MidRange
open Finset

def sumFrom (f : ℕ → ℕ) (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => sumFrom f s k + f (s+k)

private theorem sumFrom_eq (f : ℕ → ℕ) (s m : ℕ) :
    sumFrom f s m = ∑ i ∈ range m, f (s+i) := by
  induction m with
  | zero => simp [sumFrom]
  | succ m ih => rw [sumFrom, ih, sum_range_succ]

def sumBlocks (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | b+1 => sumBlocks f b + sumFrom f (32*b) 32

private theorem sumBlocks_eq (f : ℕ → ℕ) (b : ℕ) :
    sumBlocks f b = ∑ i ∈ range (32*b), f i := by
  induction b with
  | zero => simp [sumBlocks]
  | succ b ih => rw [sumBlocks, ih, sumFrom_eq, Nat.mul_succ, sum_range_add]

/-- In base 4096 the coefficient of degree d counts the vertices at level d. -/
def histogram (m : ℕ) (level : ℕ → ℕ) : ℕ :=
  sumBlocks (fun i => 4096 ^ level i) (m/32) +
    sumFrom (fun i => 4096 ^ level i) (32*(m/32)) (m%32)

/-- Truncate above degree y, then sum the remaining base-4096 digits modulo 4095. -/
def prefixCount (hist y : ℕ) := hist % (4096^(y+1)) % 4095

theorem prefixCount_eq (m y : ℕ) (level : ℕ → ℕ) (hm : m < 4095) :
    prefixCount (histogram m level) y = ((range m).filter (fun i => level i ≤ y)).card := by
  let s := (range m).filter (fun i => level i ≤ y)
  let t := (range m).filter (fun i => ¬level i ≤ y)
  let f (i : ℕ) := 4096 ^ level i
  have he : histogram m level = ∑ i ∈ range m, f i := by
    rw [histogram, sumBlocks_eq, sumFrom_eq, ← sum_range_add]
    rw [show 32*(m/32)+m%32 = m by omega]
  have hs : s.card ≤ m := (card_le_card (filter_subset ..)).trans_eq (card_range _)
  have hlow : ∑ i ∈ s, f i < 4096^(y+1) := calc
    _ ≤ ∑ _i ∈ s, 4096^y := sum_le_sum fun i hi =>
      Nat.pow_le_pow_right (by decide) (mem_filter.mp hi).2
    _ = s.card * 4096^y := by simp
    _ < 4096^(y+1) := by rw [pow_succ, mul_comm]; gcongr; omega
  have hdvd : 4096^(y+1) ∣ ∑ i ∈ t, f i :=
    Finset.dvd_sum fun i hi => pow_dvd_pow _ (by have := (mem_filter.mp hi).2; omega)
  have hsum : (∑ i ∈ s, f i) + (∑ i ∈ t, f i) = ∑ i ∈ range m, f i :=
    sum_filter_add_sum_filter_not ..
  rw [prefixCount, he, ← hsum, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd,
    add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hlow, sum_nat_mod]
  have hpow (i : ℕ) : f i % 4095 = 1 := by
    have h : Nat.ModEq 4095 4096 1 := by decide
    simpa [f, Nat.ModEq] using h.pow (level i)
  simp only [hpow, sum_const, smul_eq_mul, mul_one]
  exact Nat.mod_eq_of_lt (by omega)

end Erdos883.MidRange
