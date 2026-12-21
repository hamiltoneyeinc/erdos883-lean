module

public import Erdos883.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic

@[expose] public section

/-!
# Erdős Problem 883 — Legendre Inclusion-Exclusion, Periodicity, Quadratic-Bonferroni & Rankin

Shared arithmetic engine powering both Part (i) and Part (ii) of `JSP-000734` (Erdős #883),
using only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

open scoped BigOperators

namespace Erdos883

/-! ## 1. Finite Inclusion–Exclusion (Legendre's Lemma) -/

/-- Count of integers `k ∈ {1, ..., x}` not divisible by any element of `P`. -/
def coprimeCount (x : ℕ) (P : Finset ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun k => ∀ p ∈ P, ¬ p ∣ k).card

lemma coprimeCount_empty (x : ℕ) : coprimeCount x ∅ = x := by
  simp [coprimeCount]

lemma coprimeCount_zero (P : Finset ℕ) : coprimeCount 0 P = 0 := by
  simp [coprimeCount]

lemma coprimeCount_le (x : ℕ) (P : Finset ℕ) : coprimeCount x P ≤ x := by
  calc coprimeCount x P ≤ (Finset.Icc 1 x).card := Finset.card_filter_le _ _
    _ = x := by simp

lemma coprimeCount_anti {x : ℕ} {P₁ P₂ : Finset ℕ} (h : P₁ ⊆ P₂) :
    coprimeCount x P₂ ≤ coprimeCount x P₁ := by
  unfold coprimeCount
  apply Finset.card_le_card
  intro k hk
  simp only [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, fun p hp => hk.2 p (h hp)⟩

lemma coprimeCount_eq_coprime_card (x m : ℕ) (hm : 0 < m) :
    coprimeCount x m.primeFactors = ((Finset.Icc 1 x).filter fun k => Nat.Coprime k m).card := by
  unfold coprimeCount
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors, ne_eq, hm.ne', not_false_eq_true,
    and_true]
  constructor
  · rintro ⟨hk, h⟩
    refine ⟨hk, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpk : p ∣ k := hpd.trans (Nat.gcd_dvd_left k m)
    have hpm : p ∣ m := hpd.trans (Nat.gcd_dvd_right k m)
    exact h p ⟨hp, hpm⟩ hpk
  · rintro ⟨hk, hcop⟩
    refine ⟨hk, ?_⟩
    intro p ⟨hp, hpm⟩ hpk
    have hd : p ∣ Nat.gcd k m := Nat.dvd_gcd hpk hpm
    rw [hcop.gcd_eq_one] at hd
    exact hp.not_dvd_one hd

lemma coprimeCount_insert_add (x p : ℕ) (P : Finset ℕ) (hp : p.Prime)
    (hP : ∀ q ∈ P, Nat.Prime q) (hpP : p ∉ P) :
    coprimeCount x (insert p P) + coprimeCount (x / p) P = coprimeCount x P := by
  unfold coprimeCount
  have hdisj : Disjoint
      ((Finset.Icc 1 x).filter fun k => ∀ q ∈ insert p P, ¬ q ∣ k)
      ((Finset.Icc 1 x).filter fun k => p ∣ k ∧ ∀ q ∈ P, ¬ q ∣ k) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_insert] at hk1 hk2
    exact hk1.2 p (Or.inl rfl) hk2.2.1
  have hunion :
      ((Finset.Icc 1 x).filter fun k => ∀ q ∈ insert p P, ¬ q ∣ k) ∪
      ((Finset.Icc 1 x).filter fun k => p ∣ k ∧ ∀ q ∈ P, ¬ q ∣ k) =
      ((Finset.Icc 1 x).filter fun k => ∀ q ∈ P, ¬ q ∣ k) := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro (⟨hk, h⟩ | ⟨hk, _, h⟩)
      · exact ⟨hk, fun q hq => h q (Or.inr hq)⟩
      · exact ⟨hk, h⟩
    · rintro ⟨hk, h⟩
      by_cases hpk : p ∣ k
      · exact Or.inr ⟨hk, hpk, h⟩
      · refine Or.inl ⟨hk, ?_⟩
        rintro q (rfl | hq)
        · exact hpk
        · exact h q hq
  have hbij :
      ((Finset.Icc 1 (x / p)).filter fun k => ∀ q ∈ P, ¬ q ∣ k).card =
      ((Finset.Icc 1 x).filter fun k => p ∣ k ∧ ∀ q ∈ P, ¬ q ∣ k).card := by
    refine Finset.card_bij (fun k _ => p * k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      refine ⟨⟨by nlinarith [hp.two_le, hk.1.1], ?_⟩, dvd_mul_right p k, ?_⟩
      · calc p * k ≤ p * (x / p) := Nat.mul_le_mul_left p hk.1.2
          _ ≤ x := Nat.mul_div_le x p
      · intro q hq hqpk
        have hqprime := hP q hq
        rcases hqprime.dvd_mul.mp hqpk with hqp | hqk
        · have hqp_eq : q = p := (Nat.prime_dvd_prime_iff_eq hqprime hp).mp hqp
          exact hpP (hqp_eq ▸ hq)
        · exact hk.2 q hq hqk
    · intro a _ b _ hab
      exact mul_left_cancel₀ hp.ne_zero hab
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      rcases hm.2.1 with ⟨k, rfl⟩
      refine ⟨k, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · by_contra hk0
        have : k = 0 := by omega
        subst this
        omega
      · exact (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa [mul_comm] using hm.1.2)
      · intro q hq hqk
        exact hm.2.2 q hq (dvd_mul_of_dvd_right hqk p)
  rw [hbij, ← Finset.card_union_of_disjoint hdisj, hunion]

/-- First-order Bonferroni lower bound separating small primes `S` from large primes `L`. -/
lemma coprimeCount_union_ge_sub (x : ℕ) {S L : Finset ℕ}
    (hS : ∀ q ∈ S, Nat.Prime q) (hL : ∀ p ∈ L, Nat.Prime p) (hdisj : Disjoint S L) :
    (coprimeCount x S : ℝ) - ∑ p ∈ L, (coprimeCount (x / p) S : ℝ) ≤
      (coprimeCount x (S ∪ L) : ℝ) := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert p L' hpL' ih =>
    have hp : p.Prime := hL p (Finset.mem_insert_self p L')
    have hL' : ∀ q ∈ L', Nat.Prime q := fun q hq => hL q (Finset.mem_insert_of_mem hq)
    have hdisj' : Disjoint S L' := Disjoint.mono_right (Finset.subset_insert p L') hdisj
    have hpS : p ∉ S := fun h => Finset.disjoint_left.mp hdisj h (Finset.mem_insert_self p L')
    have hpSL' : p ∉ S ∪ L' := by simp [hpS, hpL']
    have hSL' : ∀ q ∈ S ∪ L', Nat.Prime q := fun q hq =>
      (Finset.mem_union.mp hq).elim (hS q) (hL' q)
    have hstep := coprimeCount_insert_add x p (S ∪ L') hp hSL' hpSL'
    have hstepR : (coprimeCount x (insert p (S ∪ L')) : ℝ) +
        (coprimeCount (x / p) (S ∪ L') : ℝ) = (coprimeCount x (S ∪ L') : ℝ) := by
      exact_mod_cast hstep
    have hanti : (coprimeCount (x / p) (S ∪ L') : ℝ) ≤ (coprimeCount (x / p) S : ℝ) := by
      exact_mod_cast coprimeCount_anti Finset.subset_union_left
    have hun : S ∪ insert p L' = insert p (S ∪ L') := by ext q; simp
    rw [hun, Finset.sum_insert hpL']
    linarith [ih hL' hdisj']

lemma nat_floor_div_natCast (x : ℝ) (hx : 0 ≤ x) {p : ℕ} (hp : 0 < p) :
    ⌊x / (p : ℝ)⌋₊ = ⌊x⌋₊ / p := by
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hxp : 0 ≤ x / (p : ℝ) := div_nonneg hx hpR.le
  rw [Nat.floor_eq_iff hxp]
  constructor
  · rw [le_div_iff₀ hpR]
    calc ((⌊x⌋₊ / p : ℕ) : ℝ) * (p : ℝ) = ((⌊x⌋₊ / p * p : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊x⌋₊ p
      _ ≤ x := Nat.floor_le hx
  · rw [div_lt_iff₀ hpR]
    have h1 : ⌊x⌋₊ < (⌊x⌋₊ / p + 1) * p := by
      have hmod := Nat.div_add_mod ⌊x⌋₊ p
      have hlt := Nat.mod_lt ⌊x⌋₊ hp
      nlinarith
    have h1R : (⌊x⌋₊ : ℝ) + 1 ≤ (((⌊x⌋₊ / p + 1) * p : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt h1
    have h2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    push_cast at h1R
    linarith

lemma coprimeCount_insert_real (x : ℝ) (hx : 0 ≤ x) (p : ℕ) (P : Finset ℕ) (hp : p.Prime)
    (hP : ∀ q ∈ P, Nat.Prime q) (hpP : p ∉ P) :
    (coprimeCount ⌊x⌋₊ (insert p P) : ℝ) =
      (coprimeCount ⌊x⌋₊ P : ℝ) - (coprimeCount ⌊x / (p : ℝ)⌋₊ P : ℝ) := by
  rw [nat_floor_div_natCast x hx hp.pos]
  have hadd := coprimeCount_insert_add ⌊x⌋₊ p P hp hP hpP
  have haddR : (coprimeCount ⌊x⌋₊ (insert p P) : ℝ) + (coprimeCount (⌊x⌋₊ / p) P : ℝ) =
      (coprimeCount ⌊x⌋₊ P : ℝ) := by exact_mod_cast hadd
  linarith

/-- Finite inclusion-exclusion error bound (Legendre, Jentges Lemma 3.2). -/
theorem legendre_error {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (hne : P.Nonempty)
    {x : ℝ} (hx : 0 ≤ x) :
    |(coprimeCount ⌊x⌋₊ P : ℝ) - x * ∏ p ∈ P, (1 - 1 / (p : ℝ))| < (2 : ℝ) ^ (P.card - 1) := by
  induction P using Finset.induction_on generalizing x with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert p S hpS ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self p S)
    have hS : ∀ q ∈ S, Nat.Prime q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    have hxp : 0 ≤ x / (p : ℝ) := div_nonneg hx (Nat.cast_nonneg p)
    rw [coprimeCount_insert_real x hx p S hp hS hpS, Finset.prod_insert hpS]
    have hmain : x * ((1 - 1 / (p : ℝ)) * ∏ q ∈ S, (1 - 1 / (q : ℝ))) =
        x * ∏ q ∈ S, (1 - 1 / (q : ℝ)) - (x / (p : ℝ)) * ∏ q ∈ S, (1 - 1 / (q : ℝ)) := by
      ring
    rw [hmain]
    by_cases hSe : S.Nonempty
    · have h1 := ih hS hSe hx
      have h2 := ih hS hSe hxp
      have hcard : (insert p S).card - 1 = S.card := by
        rw [Finset.card_insert_of_notMem hpS]; omega
      have hpow : (2 : ℝ) ^ ((insert p S).card - 1) = (2 : ℝ) ^ (S.card - 1) + (2 : ℝ) ^ (S.card - 1) := by
        rw [hcard]
        obtain ⟨k, hk⟩ : ∃ k, S.card = k + 1 := Nat.exists_eq_succ_of_ne_zero hSe.card_pos.ne'
        rw [hk]; simp [pow_succ]; ring
      rw [hpow]
      calc |(coprimeCount ⌊x⌋₊ S : ℝ) - (coprimeCount ⌊x / p⌋₊ S : ℝ) -
              (x * ∏ q ∈ S, (1 - 1 / (q : ℝ)) - x / p * ∏ q ∈ S, (1 - 1 / (q : ℝ)))|
          = |((coprimeCount ⌊x⌋₊ S : ℝ) - x * ∏ q ∈ S, (1 - 1 / (q : ℝ))) -
              ((coprimeCount ⌊x / p⌋₊ S : ℝ) - x / p * ∏ q ∈ S, (1 - 1 / (q : ℝ)))| := by
            congr 1; ring
        _ ≤ |(coprimeCount ⌊x⌋₊ S : ℝ) - x * ∏ q ∈ S, (1 - 1 / (q : ℝ))| +
            |(coprimeCount ⌊x / p⌋₊ S : ℝ) - x / p * ∏ q ∈ S, (1 - 1 / (q : ℝ))| := abs_sub _ _
        _ < (2 : ℝ) ^ (S.card - 1) + (2 : ℝ) ^ (S.card - 1) := add_lt_add h1 h2
    · rw [Finset.not_nonempty_iff_eq_empty] at hSe
      subst hSe
      have hcard : (insert p (∅ : Finset ℕ)).card - 1 = 0 := by simp
      rw [hcard, pow_zero, Finset.prod_empty, mul_one,
        coprimeCount_empty, coprimeCount_empty]
      have h1_lo : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx
      have h1_hi : x - 1 < (⌊x⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one x]
      have h2_lo : (⌊x / (p : ℝ)⌋₊ : ℝ) ≤ x / (p : ℝ) := Nat.floor_le hxp
      have h2_hi : x / (p : ℝ) - 1 < (⌊x / (p : ℝ)⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (x / (p : ℝ))]
      rw [abs_lt]
      constructor <;> linarith

lemma coprimeCount_nat_legendre {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) (hne : P.Nonempty)
    (x : ℕ) :
    |(coprimeCount x P : ℝ) - (x : ℝ) * ∏ p ∈ P, (1 - 1 / (p : ℝ))| < (2 : ℝ) ^ (P.card - 1) := by
  have h := legendre_error hP hne (Nat.cast_nonneg x)
  rwa [Nat.floor_natCast] at h

/-! ## 2. Totient Density `rho` and Jentges's Adjusted-Product Bound -/

/-- Totient density `ρ(v) = φ(v) / v`. -/
noncomputable def rho (v : ℕ) : ℝ :=
  (Nat.totient v : ℝ) / (v : ℝ)

lemma rho_eq_prod {v : ℕ} (hv : 0 < v) :
    rho v = ∏ p ∈ v.primeFactors, (1 - 1 / (p : ℝ)) := by
  unfold rho
  have h := Nat.totient_eq_mul_prod_factors v
  have hR : (Nat.totient v : ℝ) = (v : ℝ) * ∏ p ∈ v.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have hq := congrArg (Rat.cast (K := ℝ)) h
    simpa [Rat.cast_mul, Rat.cast_prod, Rat.cast_sub, Rat.cast_inv, Rat.cast_natCast] using hq
  rw [hR, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hv.ne')]
  congr 1; ext p; rw [one_div]

lemma rho_pos {v : ℕ} (hv : 0 < v) : 0 < rho v := by
  unfold rho
  exact div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hv)) (Nat.cast_pos.mpr hv)

lemma rho_le_one (v : ℕ) : rho v ≤ 1 := by
  unfold rho
  by_cases hv : v = 0
  · subst hv; simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv))]
    exact_mod_cast Nat.totient_le v

lemma prod_one_sub_inv_nonneg {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := by
  apply Finset.prod_nonneg
  intro p hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_lt.le
  rw [sub_nonneg, div_le_one (by positivity)]
  exact hp1

lemma prod_one_sub_inv_le_one {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) :
    ∏ p ∈ S, (1 - 1 / (p : ℝ)) ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_prime := hS a (Finset.mem_insert_self a s)
    have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha_prime.one_lt.le
    have ha_nonneg : (0 : ℝ) ≤ 1 - 1 / (a : ℝ) := by
      rw [sub_nonneg, div_le_one (by positivity)]; exact ha1
    have ha_le1 : 1 - 1 / (a : ℝ) ≤ 1 := by
      have hpos : (0 : ℝ) < 1 / (a : ℝ) := by
        have := ha_prime.pos; positivity
      linarith
    have hs_nonneg : 0 ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ)) :=
      prod_one_sub_inv_nonneg fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hs_le1 : ∏ p ∈ s, (1 - 1 / (p : ℝ)) ≤ 1 :=
      ih fun p hp => hS p (Finset.mem_insert_of_mem hp)
    nlinarith

lemma prod_one_sub_inv_union_ge {S₁ S₂ : Finset ℕ}
    (hS₁ : ∀ p ∈ S₁, Nat.Prime p) (hS₂ : ∀ p ∈ S₂, Nat.Prime p) :
    (∏ p ∈ S₁, (1 - 1 / (p : ℝ))) * (∏ p ∈ S₂, (1 - 1 / (p : ℝ))) ≤
      ∏ p ∈ S₁ ∪ S₂, (1 - 1 / (p : ℝ)) := by
  rw [← Finset.prod_union_inter]
  have h1 : 0 ≤ ∏ p ∈ S₁ ∪ S₂, (1 - 1 / (p : ℝ)) :=
    prod_one_sub_inv_nonneg fun p hp =>
      (Finset.mem_union.mp hp).elim (hS₁ p) (hS₂ p)
  have h2 : ∏ p ∈ S₁ ∩ S₂, (1 - 1 / (p : ℝ)) ≤ 1 :=
    prod_one_sub_inv_le_one fun p hp => hS₁ p (Finset.mem_inter.mp hp).1
  nlinarith

lemma rho_mul_ge {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    rho u * rho v ≤ rho (u * v) := by
  rw [rho_eq_prod hu, rho_eq_prod hv, rho_eq_prod (Nat.mul_pos hu hv),
    Nat.primeFactors_mul hu.ne' hv.ne']
  exact prod_one_sub_inv_union_ge (fun _ h => Nat.prime_of_mem_primeFactors h)
    (fun _ h => Nat.prime_of_mem_primeFactors h)

/-- Adjusted totient weight `wt_x(v) = ρ(v) - 2^{ω(v)} / √(2x)` (Jentges Section 3). -/
noncomputable def wt (x v : ℕ) : ℝ :=
  rho v - (2 : ℝ) ^ v.primeFactors.card / Real.sqrt (2 * (x : ℝ))

/-- Jentges Lemma 3.3: adjusted-product lower bound for common coprime integers. -/
theorem adjusted_product_bound {u v x : ℕ} (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v)
    (hx : 0 < x) (hwu : 0 ≤ wt x u) (hwv : 0 ≤ wt x v) :
    (x : ℝ) * wt x u * wt x v <
      (((Finset.Icc 1 x).filter fun k => Nat.Coprime k (u * v)).card : ℝ) := by
  have huv_pos : 0 < u * v := Nat.mul_pos hu hv
  have huv_gt1 : 1 < u * v := by
    by_contra hle
    have h1 : u * v = 1 := by omega
    have hu1 : u = 1 := Nat.eq_one_of_mul_eq_one_right h1
    have hv1 : v = 1 := Nat.eq_one_of_mul_eq_one_left h1
    exact huv (hu1.trans hv1.symm)
  have hne : (u * v).primeFactors.Nonempty := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd huv_gt1.ne'
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, huv_pos.ne'⟩⟩
  have hleg := coprimeCount_nat_legendre
    (fun p hp => Nat.prime_of_mem_primeFactors hp) hne x
  rw [coprimeCount_eq_coprime_card x (u * v) huv_pos, ← rho_eq_prod huv_pos] at hleg
  have hlower : (x : ℝ) * rho (u * v) - (2 : ℝ) ^ ((u * v).primeFactors.card - 1) <
      (((Finset.Icc 1 x).filter fun k => Nat.Coprime k (u * v)).card : ℝ) := by
    linarith [(abs_lt.mp hleg).1]
  have hcard_le : (u * v).primeFactors.card ≤ u.primeFactors.card + v.primeFactors.card := by
    rw [Nat.primeFactors_mul hu.ne' hv.ne']
    exact Finset.card_union_le _ _
  have hpow_le : (2 : ℝ) ^ ((u * v).primeFactors.card - 1) ≤
      (x : ℝ) * ((2 : ℝ) ^ u.primeFactors.card / Real.sqrt (2 * (x : ℝ))) *
      ((2 : ℝ) ^ v.primeFactors.card / Real.sqrt (2 * (x : ℝ))) := by
    have h2x_pos : (0 : ℝ) < 2 * (x : ℝ) := by positivity
    have hsq : Real.sqrt (2 * (x : ℝ)) * Real.sqrt (2 * (x : ℝ)) = 2 * (x : ℝ) :=
      Real.mul_self_sqrt h2x_pos.le
    have hrhs : (x : ℝ) * ((2 : ℝ) ^ u.primeFactors.card / Real.sqrt (2 * (x : ℝ))) *
        ((2 : ℝ) ^ v.primeFactors.card / Real.sqrt (2 * (x : ℝ))) =
        (2 : ℝ) ^ (u.primeFactors.card + v.primeFactors.card) / 2 := by
      rw [pow_add]
      have hxne : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx.ne'
      have hsne : Real.sqrt (2 * (x : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr h2x_pos).ne'
      calc (x : ℝ) * ((2 : ℝ) ^ u.primeFactors.card / Real.sqrt (2 * (x : ℝ))) *
            ((2 : ℝ) ^ v.primeFactors.card / Real.sqrt (2 * (x : ℝ)))
          = (x : ℝ) * ((2 : ℝ) ^ u.primeFactors.card * (2 : ℝ) ^ v.primeFactors.card) /
            (Real.sqrt (2 * (x : ℝ)) * Real.sqrt (2 * (x : ℝ))) := by ring
        _ = (x : ℝ) * ((2 : ℝ) ^ u.primeFactors.card * (2 : ℝ) ^ v.primeFactors.card) /
            (2 * (x : ℝ)) := by rw [hsq]
        _ = (2 : ℝ) ^ u.primeFactors.card * (2 : ℝ) ^ v.primeFactors.card / 2 := by
            field_simp [hxne]
    rw [hrhs]
    obtain ⟨k, hk⟩ : ∃ k, (u * v).primeFactors.card = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero hne.card_pos.ne'
    have h1 : (2 : ℝ) ^ ((u * v).primeFactors.card - 1) = (2 : ℝ) ^ (u * v).primeFactors.card / 2 := by
      rw [hk]; simp [pow_succ]
    rw [h1]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact pow_le_pow_right₀ (by norm_num) hcard_le
  set eu : ℝ := (2 : ℝ) ^ u.primeFactors.card / Real.sqrt (2 * (x : ℝ))
  set ev : ℝ := (2 : ℝ) ^ v.primeFactors.card / Real.sqrt (2 * (x : ℝ))
  have heu : 0 ≤ eu := by positivity
  have hev : 0 ≤ ev := by positivity
  have hwu' : 0 ≤ rho u - eu := hwu
  have hwv' : 0 ≤ rho v - ev := hwv
  have hrho_uv : rho u * rho v ≤ rho (u * v) := rho_mul_ge hu hv
  have hquad : wt x u * wt x v ≤ rho u * rho v - eu * ev := by
    change (rho u - eu) * (rho v - ev) ≤ rho u * rho v - eu * ev
    have hpos : 0 ≤ ev * (rho u - eu) + eu * (rho v - ev) :=
      add_nonneg (mul_nonneg hev hwu') (mul_nonneg heu hwv')
    nlinarith
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  calc (x : ℝ) * wt x u * wt x v
      = (x : ℝ) * (wt x u * wt x v) := by ring
    _ ≤ (x : ℝ) * (rho u * rho v - eu * ev) := mul_le_mul_of_nonneg_left hquad hx0
    _ = (x : ℝ) * (rho u * rho v) - (x : ℝ) * eu * ev := by ring
    _ ≤ (x : ℝ) * rho (u * v) - (2 : ℝ) ^ ((u * v).primeFactors.card - 1) := by
        have h1 : (x : ℝ) * (rho u * rho v) ≤ (x : ℝ) * rho (u * v) :=
          mul_le_mul_of_nonneg_left hrho_uv hx0
        linarith
    _ < (((Finset.Icc 1 x).filter fun k => Nat.Coprime k (u * v)).card : ℝ) := hlower

/-! ## 3. Periodicity & Exact Discrepancy Verification Engine -/

/-- The five small odd primes `Q = {3, 5, 7, 11, 13}`. -/
def Q5 : Finset ℕ := {3, 5, 7, 11, 13}

/-- Exact discrepancy bound `D_Q = 3551 / 1001` (`= 106530 / 30030`). -/
noncomputable def DQ : ℝ := (3551 : ℝ) / 1001

/-- Exact density `κ = φ(30030) / 30030 = 192 / 1001`. -/
noncomputable def kappa5 : ℝ := (192 : ℝ) / 1001

/-- Decidable coprimality check against a prime list `ps`. -/
def coprimeList (ps : List ℕ) (y : ℕ) : Bool :=
  ps.all fun p => y % p != 0

/-- Prefix count of integers `k ∈ {1, ..., y}` coprime to all primes in `ps`. -/
def coprimePrefix (ps : List ℕ) (y : ℕ) : ℕ :=
  ((Finset.Icc 1 y).filter fun k => coprimeList ps k = true).card

lemma coprimePrefix_eq_coprimeCount (ps : List ℕ) (y : ℕ) :
    coprimePrefix ps y = coprimeCount y ps.toFinset := by
  unfold coprimePrefix coprimeCount coprimeList
  congr 1; ext k
  simp only [Finset.mem_filter, List.all_eq_true, bne_iff_ne, ne_eq, List.mem_toFinset,
    Nat.dvd_iff_mod_eq_zero]

lemma coprimePrefix_zero (ps : List ℕ) : coprimePrefix ps 0 = 0 := by
  simp [coprimePrefix]

lemma coprimePrefix_succ (ps : List ℕ) (y : ℕ) :
    coprimePrefix ps (y + 1) =
      if coprimeList ps (y + 1) then coprimePrefix ps y + 1 else coprimePrefix ps y := by
  unfold coprimePrefix
  have hIcc : Finset.Icc 1 (y + 1) = insert (y + 1) (Finset.Icc 1 y) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]; simp
  · rfl

lemma coprimeList_add_mul (ps : List ℕ) (P q k : ℕ) (hP : ∀ p ∈ ps, p ∣ P) :
    coprimeList ps (q * P + k) = coprimeList ps k := by
  unfold coprimeList
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, bne_iff_ne, ne_eq]
  constructor <;> intro h p hp <;> specialize h p hp
  · rcases hP p hp with ⟨m, hm⟩
    have hmod : (q * P + k) % p = k % p := by
      rw [hm, show q * (p * m) + k = p * (q * m) + k by ring, Nat.mul_add_mod]
    rwa [hmod] at h
  · rcases hP p hp with ⟨m, hm⟩
    have hmod : (q * P + k) % p = k % p := by
      rw [hm, show q * (p * m) + k = p * (q * m) + k by ring, Nat.mul_add_mod]
    rwa [hmod]

lemma coprimePrefix_add_mul (ps : List ℕ) (P q r : ℕ) (hP : ∀ p ∈ ps, p ∣ P) :
    coprimePrefix ps (q * P + r) = q * coprimePrefix ps P + coprimePrefix ps r := by
  induction r with
  | zero =>
    simp only [Nat.add_zero, coprimePrefix_zero]
    induction q with
    | zero => simp [coprimePrefix_zero]
    | succ q' ih =>
      rw [Nat.succ_mul, Nat.succ_mul]
      -- Split Icc 1 (q'*P + P) = Icc 1 (q'*P) ∪ Icc (q'*P + 1) (q'*P + P)
      unfold coprimePrefix
      have hdisj : Disjoint
          ((Finset.Icc 1 (q' * P)).filter fun k => coprimeList ps k = true)
          ((Finset.Icc (q' * P + 1) (q' * P + P)).filter fun k => coprimeList ps k = true) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_filter, Finset.mem_Icc] at hk1 hk2; omega
      have hunion :
          ((Finset.Icc 1 (q' * P + P)).filter fun k => coprimeList ps k = true) =
          ((Finset.Icc 1 (q' * P)).filter fun k => coprimeList ps k = true) ∪
          ((Finset.Icc (q' * P + 1) (q' * P + P)).filter fun k => coprimeList ps k = true) := by
        ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hc⟩
          by_cases hk : k ≤ q' * P
          · exact Or.inl ⟨⟨h1, hk⟩, hc⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, hc⟩
        · rintro (⟨⟨h1, h2⟩, hc⟩ | ⟨⟨h1, h2⟩, hc⟩)
          · exact ⟨⟨h1, by omega⟩, hc⟩
          · exact ⟨⟨by omega, h2⟩, hc⟩
      have hbij :
          ((Finset.Icc (q' * P + 1) (q' * P + P)).filter fun k => coprimeList ps k = true).card =
          ((Finset.Icc 1 P).filter fun k => coprimeList ps k = true).card := by
        refine Finset.card_bij (fun k _ => k - q' * P) ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          have heq : q' * P + (k - q' * P) = k := by omega
          rw [← coprimeList_add_mul ps P q' (k - q' * P) hP, heq]
          exact hk.2
        · intro a ha b hb h
          simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb; omega
        · intro m hm
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm
          refine ⟨q' * P + m, ?_, by omega⟩
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨by omega, by omega⟩, by rw [coprimeList_add_mul ps P q' m hP]; exact hm.2⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj, hbij]
      change coprimePrefix ps (q' * P) + coprimePrefix ps P = q' * coprimePrefix ps P + coprimePrefix ps P
      rw [ih]
  | succ r' ih =>
    rw [← Nat.add_assoc, coprimePrefix_succ, coprimePrefix_succ,
      Nat.add_assoc, coprimeList_add_mul ps P q (r' + 1) hP, ih]
    split_ifs <;> omega

/-- Binary-tree checker verifying `1001 * |P * c(y) - phi * y| ≤ 3551 * P` for `y ∈ [start, hi)`. -/
def checkDiscrepTree (ps : List ℕ) (P phi : ℕ) (d start hi cnt0 : ℕ) : ℕ × Bool :=
  match d with
  | 0 =>
    if start < hi then
      let cnt' := if coprimeList ps start then cnt0 + 1 else cnt0
      let ok1 := 1001 * (phi * start) ≤ 1001 * (P * cnt') + 3551 * P
      let ok2 := 1001 * (P * cnt') ≤ 1001 * (phi * start) + 3551 * P
      (cnt', ok1 && ok2)
    else
      (cnt0, true)
  | d' + 1 =>
    let half := 1 <<< d'
    let (cnt1, ok1) := checkDiscrepTree ps P phi d' start hi cnt0
    if ok1 then checkDiscrepTree ps P phi d' (start + half) hi cnt1
    else (cnt1, false)

lemma checkDiscrepTree_spec (ps : List ℕ) (P phi : ℕ) :
    ∀ (d start hi : ℕ), 1 ≤ start →
      (checkDiscrepTree ps P phi d start hi (coprimePrefix ps (start - 1))).2 = true →
      (if start < hi then
        (checkDiscrepTree ps P phi d start hi (coprimePrefix ps (start - 1))).1 =
          coprimePrefix ps (min hi (start + 2 ^ d) - 1)
       else
        (checkDiscrepTree ps P phi d start hi (coprimePrefix ps (start - 1))).1 =
          coprimePrefix ps (start - 1)) ∧
      (∀ y, start ≤ y → y < min hi (start + 2 ^ d) →
        1001 * (phi * y) ≤ 1001 * (P * coprimePrefix ps y) + 3551 * P ∧
        1001 * (P * coprimePrefix ps y) ≤ 1001 * (phi * y) + 3551 * P) := by
  intro d
  induction d with
  | zero =>
    intro start hi hst hok
    simp only [checkDiscrepTree, pow_zero] at hok ⊢
    by_cases hlt : start < hi
    · simp only [hlt, ↓reduceIte] at hok ⊢
      have hmin : min hi (start + 1) - 1 = start := by omega
      have hsucc : coprimePrefix ps start =
          if coprimeList ps start then coprimePrefix ps (start - 1) + 1 else coprimePrefix ps (start - 1) := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : start ≠ 0)
        simpa using coprimePrefix_succ ps k
      refine ⟨by rw [hmin, hsucc], ?_⟩
      intro y hy1 hy2
      have hyeq : y = start := by omega
      subst hyeq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
      rw [← hsucc] at hok
      exact hok
    · simp only [hlt, ↓reduceIte]
      exact ⟨trivial, fun y hy1 hy2 => by omega⟩
  | succ d' ih =>
    intro start hi hst hok
    have hpow : 1 <<< d' = 2 ^ d' := by simp [Nat.shiftLeft_eq]
    have hpow2 : 2 ^ (d' + 1) = 2 ^ d' + 2 ^ d' := by ring
    have h2pos : 1 ≤ 2 ^ d' := Nat.one_le_two_pow
    simp only [checkDiscrepTree, hpow] at hok ⊢
    set res1 := checkDiscrepTree ps P phi d' start hi (coprimePrefix ps (start - 1))
    have hok1 : res1.2 = true := by
      by_contra hf
      simp [hf] at hok
    simp only [hok1, ↓reduceIte] at hok ⊢
    have h1 := ih start hi hst hok1
    have hnoop : ∀ (d2 s2 c2 : ℕ), hi ≤ s2 → checkDiscrepTree ps P phi d2 s2 hi c2 = (c2, true) := by
      intro d2
      induction d2 with
      | zero => intro s2 c2 hs2; simp [checkDiscrepTree, Nat.not_lt.mpr hs2]
      | succ d2' ih2 =>
        intro s2 c2 hs2
        have hpow_d2 : 1 <<< d2' = 2 ^ d2' := by simp [Nat.shiftLeft_eq]
        simp only [checkDiscrepTree, hpow_d2]
        rw [ih2 s2 c2 hs2]; simp only [↓reduceIte]
        exact ih2 (s2 + 2 ^ d2') c2 (Nat.le_trans hs2 (Nat.le_add_right s2 _))
    by_cases hlt1 : start < hi
    · simp only [hlt1, ↓reduceIte] at h1 ⊢
      by_cases hlt2 : start + 2 ^ d' < hi
      · have hmin1 : min hi (start + 2 ^ d') - 1 = start + 2 ^ d' - 1 := by omega
        have hcnt1 : res1.1 = coprimePrefix ps (start + 2 ^ d' - 1) := by rw [h1.1, hmin1]
        rw [hcnt1] at hok ⊢
        have h2 := ih (start + 2 ^ d') hi (Nat.le_trans hst (Nat.le_add_right start _)) hok
        simp only [hlt2, ↓reduceIte] at h2
        refine ⟨?_, ?_⟩
        · rw [h2.1]; congr 1; omega
        · intro y hy1 hy2
          by_cases hy_split : y < start + 2 ^ d'
          · exact h1.2 y hy1 (by omega)
          · exact h2.2 y (by omega) (by omega)
      · have hmin1 : min hi (start + 2 ^ d') - 1 = hi - 1 := by omega
        have hcnt1 : res1.1 = coprimePrefix ps (hi - 1) := by rw [h1.1, hmin1]
        rw [hnoop d' (start + 2 ^ d') res1.1 (by omega)]
        refine ⟨by rw [hcnt1]; congr 1; omega, ?_⟩
        intro y hy1 hy2
        exact h1.2 y hy1 (by omega)
    · simp only [hlt1, ↓reduceIte] at h1 ⊢
      rw [hnoop d' (start + 2 ^ d') res1.1 (Nat.le_trans (Nat.not_lt.mp hlt1) (Nat.le_add_right start _))]
      exact ⟨h1.1, fun y hy1 hy2 => by omega⟩

/-! ## 4. Quadratic-Bonferroni Pair Bound -/

/-- Exact 1-line quadratic inequality `(1 - a - 2a^2)(1 - b - 2b^2) ≤ 1 - a - b` for `a, b ∈ [0, 1/2]`. -/
lemma quad_bonferroni_factor {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 2) :
    (1 - a - 2 * a ^ 2) * (1 - b - 2 * b ^ 2) ≤ 1 - a - b := by
  have h1 : 0 ≤ (a - b) ^ 2 := sq_nonneg (a - b)
  have h2 : 0 ≤ a * b * (1 - 4 * a * b) := by
    apply mul_nonneg (mul_nonneg ha0 hb0)
    nlinarith
  have h3 : 0 ≤ 2 * a ^ 2 * (1 - b) + 2 * b ^ 2 * (1 - a) - a ^ 2 - b ^ 2 := by
    have : 2 * a ^ 2 * (1 - b) + 2 * b ^ 2 * (1 - a) - a ^ 2 - b ^ 2 =
        a ^ 2 * (1 - 2 * b) + b ^ 2 * (1 - 2 * a) := by ring
    rw [this]
    exact add_nonneg (mul_nonneg (sq_nonneg a) (by linarith)) (mul_nonneg (sq_nonneg b) (by linarith))
  nlinarith

/-- Large-prime reciprocal sum `s_L(v) = ∑_{p | v, p ∉ Q5} 1/p`. -/
noncomputable def sLarge (v : ℕ) : ℝ :=
  ∑ p ∈ v.primeFactors \ Q5, (1 : ℝ) / (p : ℝ)

noncomputable def alphaQ (v : ℕ) : ℝ :=
  if sLarge v ≤ 1 / 2 then
    (∏ p ∈ v.primeFactors ∩ Q5, (1 - 1 / (p : ℝ))) *
      (1 - sLarge v - 2 * (sLarge v) ^ 2)
  else 0

noncomputable def quadBonfWeight (x : ℕ) (c0 : ℝ) (v : ℕ) : ℝ :=
  alphaQ v - DQ * (1 + 2 * ((v.primeFactors \ Q5).card : ℝ)) / (2 * c0 * (x : ℝ))

/-- Main Quadratic-Bonferroni pair bound (given the exact subset discrepancy `hDQ` on `Q5`). -/
theorem quad_bonferroni_pair_bound
    (hDQ : ∀ S ⊆ Q5, ∀ y : ℕ,
      |(coprimeCount y S : ℝ) - (y : ℝ) * ∏ p ∈ S, (1 - 1 / (p : ℝ))| ≤ DQ)
    {u v x : ℕ} (hu : 0 < u) (hv : 0 < v) (hx : 0 < x)
    {c0 t : ℝ} (hc0 : 0 < c0) (ht : c0 ≤ t)
    (hwu : t ≤ quadBonfWeight x c0 u) (hwv : t ≤ quadBonfWeight x c0 v) :
    (x : ℝ) * t ^ 2 <
      (((Finset.Icc 1 x).filter fun k => Nat.Coprime k (u * v)).card : ℝ) := by
  have huv_pos : 0 < u * v := Nat.mul_pos hu hv
  rw [← coprimeCount_eq_coprime_card x (u * v) huv_pos, Nat.primeFactors_mul hu.ne' hv.ne']
  set Su := u.primeFactors ∩ Q5
  set Sv := v.primeFactors ∩ Q5
  set Lu := u.primeFactors \ Q5
  set Lv := v.primeFactors \ Q5
  set S := Su ∪ Sv
  set L := Lu ∪ Lv
  have hpart : u.primeFactors ∪ v.primeFactors = S ∪ L := by
    ext p
    simp only [S, L, Su, Sv, Lu, Lv, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases hp : p ∈ Q5 <;> tauto
  rw [hpart]
  have hS_sub : S ⊆ Q5 := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have hS_prime : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp h).1
    · exact Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp h).1
  have hL_prime : ∀ p ∈ L, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp h).1
    · exact Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp h).1
  have hdisj : Disjoint S L := by
    rw [Finset.disjoint_left]
    intro p hpS hpL
    have hpQ : p ∈ Q5 := hS_sub hpS
    rcases Finset.mem_union.mp hpL with h | h
    · exact (Finset.mem_sdiff.mp h).2 hpQ
    · exact (Finset.mem_sdiff.mp h).2 hpQ
  have hbonf := coprimeCount_union_ge_sub x hS_prime hL_prime hdisj
  set rS : ℝ := ∏ p ∈ S, (1 - 1 / (p : ℝ))
  have hrS_nonneg : 0 ≤ rS := prod_one_sub_inv_nonneg hS_prime
  have hmain_lo : (x : ℝ) * rS - DQ ≤ (coprimeCount x S : ℝ) := by
    have := (abs_le.mp (hDQ S hS_sub x)).1
    linarith
  have hsub_hi : ∑ p ∈ L, (coprimeCount (x / p) S : ℝ) ≤
      (x : ℝ) * rS * (∑ p ∈ L, (1 : ℝ) / (p : ℝ)) + (L.card : ℝ) * DQ := by
    calc ∑ p ∈ L, (coprimeCount (x / p) S : ℝ)
        ≤ ∑ p ∈ L, (((x / p : ℕ) : ℝ) * rS + DQ) := by
          apply Finset.sum_le_sum
          intro p _
          have := (abs_le.mp (hDQ S hS_sub (x / p))).2
          linarith
      _ ≤ ∑ p ∈ L, (((x : ℝ) / (p : ℝ)) * rS + DQ) := by
          apply Finset.sum_le_sum
          intro p _
          have hfl : ((x / p : ℕ) : ℝ) ≤ (x : ℝ) / (p : ℝ) := Nat.cast_div_le
          nlinarith
      _ = (x : ℝ) * rS * (∑ p ∈ L, (1 : ℝ) / (p : ℝ)) + (L.card : ℝ) * DQ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
          congr 1; apply Finset.sum_congr rfl; intro p _; ring
  have hL_sum_le : ∑ p ∈ L, (1 : ℝ) / (p : ℝ) ≤ sLarge u + sLarge v := by
    unfold sLarge
    have h1 := Finset.sum_union_inter (s₁ := Lu) (s₂ := Lv) (f := fun p => (1 : ℝ) / (p : ℝ))
    have h2 : 0 ≤ ∑ p ∈ Lu ∩ Lv, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun p _ => by positivity
    change ∑ p ∈ Lu ∪ Lv, (1 : ℝ) / (p : ℝ) ≤ (∑ p ∈ Lu, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ Lv, (1 : ℝ) / (p : ℝ)
    linarith
  have hL_card_le : (L.card : ℝ) ≤ (Lu.card : ℝ) + (Lv.card : ℝ) := by
    exact_mod_cast Finset.card_union_le Lu Lv
  have hDQ_pos : 0 < DQ := by unfold DQ; norm_num
  have hstep1 : (x : ℝ) * rS * (1 - sLarge u - sLarge v) -
      DQ * (1 + (Lu.card : ℝ) + (Lv.card : ℝ)) ≤ (coprimeCount x (S ∪ L) : ℝ) := by
    have hxr : 0 ≤ (x : ℝ) * rS := mul_nonneg (Nat.cast_nonneg x) hrS_nonneg
    have hmul_sum : (x : ℝ) * rS * (∑ p ∈ L, (1 : ℝ) / (p : ℝ)) ≤
        (x : ℝ) * rS * (sLarge u + sLarge v) := mul_le_mul_of_nonneg_left hL_sum_le hxr
    have hmul_card : (L.card : ℝ) * DQ ≤ ((Lu.card : ℝ) + (Lv.card : ℝ)) * DQ :=
      mul_le_mul_of_nonneg_right hL_card_le hDQ_pos.le
    linarith
  have hEu_pos : 0 < DQ * (1 + 2 * (Lu.card : ℝ)) / (2 * (x : ℝ)) := by positivity
  have hEv_pos : 0 < DQ * (1 + 2 * (Lv.card : ℝ)) / (2 * (x : ℝ)) := by positivity
  have hsu_nonneg : 0 ≤ sLarge u := Finset.sum_nonneg fun p _ => by positivity
  have hsv_nonneg : 0 ≤ sLarge v := Finset.sum_nonneg fun p _ => by positivity
  have hsu_le : sLarge u ≤ 1 / 2 := by
    by_contra hgt
    have ha0 : alphaQ u = 0 := by rw [alphaQ, if_neg hgt]
    unfold quadBonfWeight at hwu
    rw [ha0] at hwu
    have hneg : 0 < DQ * (1 + 2 * ((u.primeFactors \ Q5).card : ℝ)) / (2 * c0 * (x : ℝ)) := by positivity
    linarith
  have hsv_le : sLarge v ≤ 1 / 2 := by
    by_contra hgt
    have ha0 : alphaQ v = 0 := by rw [alphaQ, if_neg hgt]
    unfold quadBonfWeight at hwv
    rw [ha0] at hwv
    have hneg : 0 < DQ * (1 + 2 * ((v.primeFactors \ Q5).card : ℝ)) / (2 * c0 * (x : ℝ)) := by positivity
    linarith
  have hau_eq : alphaQ u = (∏ p ∈ Su, (1 - 1 / (p : ℝ))) * (1 - sLarge u - 2 * (sLarge u) ^ 2) := by
    rw [alphaQ, if_pos hsu_le]
  have hav_eq : alphaQ v = (∏ p ∈ Sv, (1 - 1 / (p : ℝ))) * (1 - sLarge v - 2 * (sLarge v) ^ 2) := by
    rw [alphaQ, if_pos hsv_le]
  have hrS_ge : (∏ p ∈ Su, (1 - 1 / (p : ℝ))) * (∏ p ∈ Sv, (1 - 1 / (p : ℝ))) ≤ rS :=
    prod_one_sub_inv_union_ge (fun _ h => Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp h).1)
      (fun _ h => Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp h).1)
  have hquad := quad_bonferroni_factor hsu_nonneg hsu_le hsv_nonneg hsv_le
  have h1_nonneg : 0 ≤ 1 - sLarge u - sLarge v := by linarith
  have hprod_nonneg : 0 ≤ (∏ p ∈ Su, (1 - 1 / (p : ℝ))) * (∏ p ∈ Sv, (1 - 1 / (p : ℝ))) :=
    mul_nonneg (prod_one_sub_inv_nonneg fun _ h => Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp h).1)
      (prod_one_sub_inv_nonneg fun _ h => Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp h).1)
  have halpha_le : alphaQ u * alphaQ v ≤ rS * (1 - sLarge u - sLarge v) := by
    rw [hau_eq, hav_eq]
    calc (∏ p ∈ Su, (1 - 1 / (p : ℝ))) * (1 - sLarge u - 2 * (sLarge u) ^ 2) *
          ((∏ p ∈ Sv, (1 - 1 / (p : ℝ))) * (1 - sLarge v - 2 * (sLarge v) ^ 2))
        = ((∏ p ∈ Su, (1 - 1 / (p : ℝ))) * (∏ p ∈ Sv, (1 - 1 / (p : ℝ)))) *
          ((1 - sLarge u - 2 * (sLarge u) ^ 2) * (1 - sLarge v - 2 * (sLarge v) ^ 2)) := by ring
      _ ≤ ((∏ p ∈ Su, (1 - 1 / (p : ℝ))) * (∏ p ∈ Sv, (1 - 1 / (p : ℝ)))) *
          (1 - sLarge u - sLarge v) := mul_le_mul_of_nonneg_left hquad hprod_nonneg
      _ ≤ rS * (1 - sLarge u - sLarge v) := mul_le_mul_of_nonneg_right hrS_ge h1_nonneg
  set Eu : ℝ := DQ * (1 + 2 * (Lu.card : ℝ)) / (2 * (x : ℝ))
  set Ev : ℝ := DQ * (1 + 2 * (Lv.card : ℝ)) / (2 * (x : ℝ))
  have ht_pos : 0 < t := lt_of_lt_of_le hc0 ht
  have hau_ge : t + Eu / t ≤ alphaQ u := by
    have hdiv : Eu / t ≤ Eu / c0 := div_le_div_of_nonneg_left hEu_pos.le hc0 ht
    have hrew : Eu / c0 = DQ * (1 + 2 * ((u.primeFactors \ Q5).card : ℝ)) / (2 * c0 * (x : ℝ)) := by
      simp only [Eu, Lu]; ring
    unfold quadBonfWeight at hwu
    linarith
  have hav_ge : t + Ev / t ≤ alphaQ v := by
    have hdiv : Ev / t ≤ Ev / c0 := div_le_div_of_nonneg_left hEv_pos.le hc0 ht
    have hrew : Ev / c0 = DQ * (1 + 2 * ((v.primeFactors \ Q5).card : ℝ)) / (2 * c0 * (x : ℝ)) := by
      simp only [Ev, Lv]; ring
    unfold quadBonfWeight at hwv
    linarith
  have hstrict : t ^ 2 + Eu + Ev < alphaQ u * alphaQ v := by
    have hmul : (t + Eu / t) * (t + Ev / t) ≤ alphaQ u * alphaQ v :=
      mul_le_mul hau_ge hav_ge (by positivity) (by linarith [show (0 : ℝ) < t + Eu / t by positivity])
    have hexp : (t + Eu / t) * (t + Ev / t) = t ^ 2 + Eu + Ev + Eu * Ev / t ^ 2 := by
      field_simp [ht_pos.ne']; ring
    have hpos : 0 < Eu * Ev / t ^ 2 := by positivity
    linarith
  have hxpos : (0 : ℝ) < x := Nat.cast_pos.mpr hx
  have hsumE : (x : ℝ) * (Eu + Ev) = DQ * (1 + (Lu.card : ℝ) + (Lv.card : ℝ)) := by
    simp only [Eu, Ev]
    field_simp [hxpos.ne']
    ring
  calc (x : ℝ) * t ^ 2
      < (x : ℝ) * (alphaQ u * alphaQ v - (Eu + Ev)) :=
        mul_lt_mul_of_pos_left (by linarith [hstrict]) hxpos
    _ = (x : ℝ) * (alphaQ u * alphaQ v) - DQ * (1 + (Lu.card : ℝ) + (Lv.card : ℝ)) := by
        rw [mul_sub, hsumE]
    _ ≤ (x : ℝ) * (rS * (1 - sLarge u - sLarge v)) - DQ * (1 + (Lu.card : ℝ) + (Lv.card : ℝ)) := by
        have := mul_le_mul_of_nonneg_left halpha_le hxpos.le
        linarith
    _ = (x : ℝ) * rS * (1 - sLarge u - sLarge v) - DQ * (1 + (Lu.card : ℝ) + (Lv.card : ℝ)) := by
        ring
    _ ≤ (coprimeCount x (S ∪ L) : ℝ) := hstep1

/-! ## 5. Elementary Telescoping Sum Bound -/

/-- Exact telescoping identity `∑ k ∈ Icc a b, 1 / (k * (k + 1)) = 1 / a - 1 / (b + 1)`. -/
lemma sum_inv_mul_succ {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ∑ k ∈ Finset.Icc a b, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) =
      1 / (a : ℝ) - 1 / ((b : ℝ) + 1) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  | succ m hm ih =>
    have hIcc : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hm2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- Elementary upper bound `∑ k ∈ Icc a b, 1 / k^2 ≤ 1 / (a - 1)` for `a ≥ 2`. -/
lemma sum_inv_sq_le {a b : ℕ} (ha : 2 ≤ a) :
    ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((a - 1 : ℕ) : ℝ) := by
  by_cases hab : a ≤ b
  · have hstep : ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ) ^ 2 ≤
        ∑ k ∈ Finset.Icc (a - 1) (b - 1), (1 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
      have hbij : ∑ k ∈ Finset.Icc a b, (1 : ℝ) / (k : ℝ) ^ 2 =
          ∑ j ∈ Finset.Icc (a - 1) (b - 1), (1 : ℝ) / (((j + 1 : ℕ) : ℝ) ^ 2) := by
        refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          exact ⟨j + 1, by simp only [Finset.mem_Icc]; omega, by omega⟩
        · intro k hk; simp only [Finset.mem_Icc] at hk
          have : k - 1 + 1 = k := by omega
          rw [this]
      rw [hbij]
      apply Finset.sum_le_sum
      intro j hj
      simp only [Finset.mem_Icc] at hj
      have hjpos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
      have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have htel := sum_inv_mul_succ (a := a - 1) (b := b - 1) (by omega) (by omega)
    have hnonneg : (0 : ℝ) ≤ 1 / (((b - 1 : ℕ) : ℝ) + 1) := by positivity
    linarith
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty]
    positivity

end Erdos883
