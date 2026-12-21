module

public import Erdos883.Legendre

@[expose] public section

/-!
# Erdős Problem 883 — Exact Period Discrepancy on `P = 30030` and All Subsets of `Q5 = {3,5,7,11,13}`

Proves `period30030_discrepancy`, `subsetQ5_discrepancy`, and `quad_bonferroni_pair_bound_Q5`
using pure-kernel `decide` (zero `native_decide`, zero `Lean.ofReduceBool`) via exact half-period
antisymmetry.
-/

open scoped BigOperators

namespace Erdos883

private lemma coprimeList_sub (ps : List ℕ) (P k : ℕ) (hP : ∀ p ∈ ps, p ∣ P) (hk : k ≤ P) :
    coprimeList ps (P - k) = coprimeList ps k := by
  unfold coprimeList
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, bne_iff_ne, ne_eq, ← Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro h p hp hpk
    exact h p hp (Nat.dvd_sub (hP p hp) hpk)
  · intro h p hp hsub
    have hadd : P - k + k = P := Nat.sub_add_cancel hk
    exact h p hp ((Nat.dvd_add_right hsub).mp (hadd.symm ▸ hP p hp))

/-- Exact half-period complement identity: when `∀ p ∈ ps, p ∣ P` and `coprimeList ps P = false`,
for every `r < P`, `coprimePrefix ps r + coprimePrefix ps (P - 1 - r) = coprimePrefix ps P`. -/
lemma coprimePrefix_symm (ps : List ℕ) (P r : ℕ) (hP : ∀ p ∈ ps, p ∣ P)
    (hP_not : coprimeList ps P = false) (hr : r < P) :
    coprimePrefix ps r + coprimePrefix ps (P - 1 - r) = coprimePrefix ps P := by
  have hPe : coprimePrefix ps P = coprimePrefix ps (P - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : P ≠ 0)
    rw [coprimePrefix_succ, hP_not]
    simp
  rw [hPe]
  unfold coprimePrefix
  have hdisj : Disjoint
      ((Finset.Icc 1 r).filter fun k => coprimeList ps k = true)
      ((Finset.Icc (r + 1) (P - 1)).filter fun k => coprimeList ps k = true) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk1 hk2; omega
  have hunion :
      ((Finset.Icc 1 (P - 1)).filter fun k => coprimeList ps k = true) =
      ((Finset.Icc 1 r).filter fun k => coprimeList ps k = true) ∪
      ((Finset.Icc (r + 1) (P - 1)).filter fun k => coprimeList ps k = true) := by
    ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hc⟩
      by_cases hk : k ≤ r
      · exact Or.inl ⟨⟨h1, hk⟩, hc⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hc⟩
    · rintro (⟨⟨h1, h2⟩, hc⟩ | ⟨⟨h1, h2⟩, hc⟩)
      · exact ⟨⟨h1, by omega⟩, hc⟩
      · exact ⟨⟨by omega, h2⟩, hc⟩
  have hbij :
      ((Finset.Icc 1 (P - 1 - r)).filter fun k => coprimeList ps k = true).card =
      ((Finset.Icc (r + 1) (P - 1)).filter fun k => coprimeList ps k = true).card := by
    refine Finset.card_bij (fun k _ => P - k) ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [coprimeList_sub ps P k hP (by omega)]
      exact hk.2
    · intro a ha b hb h
      simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb; omega
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      refine ⟨P - m, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [coprimeList_sub ps P m hP (by omega)]
      exact hm.2
  rw [hunion, Finset.card_union_of_disjoint hdisj, hbij]

/-- Binary-tree half-period checker verifying BOTH `c(y)` and `c(y-1)` against `phi * y / P ± 3551/1001`. -/
def checkHalfTree (ps : List ℕ) (P phi : ℕ) (d start hi cnt0 : ℕ) : ℕ × Bool :=
  match d with
  | 0 =>
    if start < hi then
      let ok0a := 1001 * (phi * start) ≤ 1001 * (P * cnt0) + 3551 * P
      let ok0b := 1001 * (P * cnt0) ≤ 1001 * (phi * start) + 3551 * P
      let cnt' := if coprimeList ps start then cnt0 + 1 else cnt0
      let ok1a := 1001 * (phi * start) ≤ 1001 * (P * cnt') + 3551 * P
      let ok1b := 1001 * (P * cnt') ≤ 1001 * (phi * start) + 3551 * P
      (cnt', ok0a && ok0b && ok1a && ok1b)
    else
      (cnt0, true)
  | d' + 1 =>
    let half := 1 <<< d'
    let (cnt1, ok1) := checkHalfTree ps P phi d' start hi cnt0
    if ok1 then checkHalfTree ps P phi d' (start + half) hi cnt1
    else (cnt1, false)

lemma checkHalfTree_spec (ps : List ℕ) (P phi : ℕ) :
    ∀ (d start hi : ℕ), 1 ≤ start →
      (checkHalfTree ps P phi d start hi (coprimePrefix ps (start - 1))).2 = true →
      (if start < hi then
        (checkHalfTree ps P phi d start hi (coprimePrefix ps (start - 1))).1 =
          coprimePrefix ps (min hi (start + 2 ^ d) - 1)
       else
        (checkHalfTree ps P phi d start hi (coprimePrefix ps (start - 1))).1 =
          coprimePrefix ps (start - 1)) ∧
      (∀ y, start ≤ y → y < min hi (start + 2 ^ d) →
        (1001 * (phi * y) ≤ 1001 * (P * coprimePrefix ps (y - 1)) + 3551 * P ∧
         1001 * (P * coprimePrefix ps (y - 1)) ≤ 1001 * (phi * y) + 3551 * P) ∧
        (1001 * (phi * y) ≤ 1001 * (P * coprimePrefix ps y) + 3551 * P ∧
         1001 * (P * coprimePrefix ps y) ≤ 1001 * (phi * y) + 3551 * P)) := by
  intro d
  induction d with
  | zero =>
    intro start hi hst hok
    simp only [checkHalfTree, pow_zero] at hok ⊢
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
      exact ⟨⟨hok.1.1.1, hok.1.1.2⟩, ⟨hok.1.2, hok.2⟩⟩
    · simp only [hlt, ↓reduceIte]
      exact ⟨trivial, fun y hy1 hy2 => by omega⟩
  | succ d' ih =>
    intro start hi hst hok
    have hpow : 1 <<< d' = 2 ^ d' := by simp [Nat.shiftLeft_eq]
    have hpow2 : 2 ^ (d' + 1) = 2 ^ d' + 2 ^ d' := by ring
    have h2pos : 1 ≤ 2 ^ d' := Nat.one_le_two_pow
    simp only [checkHalfTree, hpow] at hok ⊢
    set res1 := checkHalfTree ps P phi d' start hi (coprimePrefix ps (start - 1))
    have hok1 : res1.2 = true := by
      by_contra hf; simp [hf] at hok
    simp only [hok1, ↓reduceIte] at hok ⊢
    have h1 := ih start hi hst hok1
    have hnoop : ∀ (d2 s2 c2 : ℕ), hi ≤ s2 → checkHalfTree ps P phi d2 s2 hi c2 = (c2, true) := by
      intro d2
      induction d2 with
      | zero => intro s2 c2 hs2; simp [checkHalfTree, Nat.not_lt.mpr hs2]
      | succ d2' ih2 =>
        intro s2 c2 hs2
        have hpow_d2 : 1 <<< d2' = 2 ^ d2' := by simp [Nat.shiftLeft_eq]
        simp only [checkHalfTree, hpow_d2]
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
        refine ⟨by rw [h2.1]; congr 1; omega, ?_⟩
        intro y hy1 hy2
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

private lemma prod_one_sub_inv_of_list (ps : List ℕ) (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, Nat.Prime p) :
    (((ps.map (· - 1)).prod : ℕ) : ℝ) / ((ps.prod : ℕ) : ℝ) =
      ∏ p ∈ ps.toFinset, (1 - 1 / (p : ℝ)) := by
  induction ps with
  | nil => simp
  | cons p tl ih =>
    rw [List.nodup_cons] at hnd
    have hp : p.Prime := hpr p (by simp)
    have htl : ∀ q ∈ tl, Nat.Prime q := fun q hq => hpr q (by simp [hq])
    have hnotin : p ∉ tl.toFinset := by simpa using hnd.1
    rw [List.toFinset_cons, Finset.prod_insert hnotin, ← ih hnd.2 htl]
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    have hp1 : 1 ≤ p := hp.one_lt.le
    have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hPne : ((tl.prod : ℕ) : ℝ) ≠ 0 := by
      have : 0 < tl.prod := List.prod_pos fun q hq => (htl q hq).pos
      exact Nat.cast_ne_zero.mpr this.ne'
    have hsub : ((p - 1 : ℕ) : ℝ) / (p : ℝ) = 1 - 1 / (p : ℝ) := by
      rw [Nat.cast_sub hp1, Nat.cast_one]
      field_simp [hpR]
    rw [← hsub]
    ring

private lemma primeFactors_list_prod (ps : List ℕ) (hpr : ∀ p ∈ ps, Nat.Prime p) :
    ps.prod.primeFactors = ps.toFinset := by
  induction ps with
  | nil => simp
  | cons p tl ih =>
    have hp : p.Prime := hpr p (by simp)
    have htl : ∀ q ∈ tl, Nat.Prime q := fun q hq => hpr q (by simp [hq])
    have htl_pos : 0 < tl.prod := List.prod_pos fun q hq => (htl q hq).pos
    rw [List.prod_cons, Nat.primeFactors_mul hp.ne_zero htl_pos.ne', hp.primeFactors,
      ih htl, List.toFinset_cons, Finset.singleton_union]

private lemma totient_list_prod (ps : List ℕ) (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, Nat.Prime p) :
    Nat.totient ps.prod = (ps.map (· - 1)).prod := by
  induction ps with
  | nil => simp
  | cons p tl ih =>
    rw [List.nodup_cons] at hnd
    have hp : p.Prime := hpr p (by simp)
    have htl : ∀ q ∈ tl, Nat.Prime q := fun q hq => hpr q (by simp [hq])
    have htl_pos : 0 < tl.prod := List.prod_pos fun q hq => (htl q hq).pos
    have hcop : Nat.Coprime p tl.prod := by
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro hdvd
      have hmem : p ∈ tl.prod.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hdvd, htl_pos.ne'⟩
      rw [primeFactors_list_prod tl htl, List.mem_toFinset] at hmem
      exact hnd.1 hmem
    rw [List.prod_cons, Nat.totient_mul hcop, Nat.totient_prime hp,
      ih hnd.2 htl, List.map_cons, List.prod_cons]

private lemma coprimePrefix_full_period (ps : List ℕ) (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, Nat.Prime p) :
    coprimePrefix ps ps.prod = (ps.map (· - 1)).prod := by
  have hPpos : 0 < ps.prod := List.prod_pos fun q hq => (hpr q hq).pos
  rw [coprimePrefix_eq_coprimeCount, ← primeFactors_list_prod ps hpr,
    coprimeCount_eq_coprime_card ps.prod ps.prod hPpos]
  have htot_eq : ((Finset.Icc 1 ps.prod).filter fun k => Nat.Coprime k ps.prod).card =
      Nat.totient ps.prod := by
    by_cases hP1 : ps.prod = 1
    · rw [hP1]; decide
    · rw [Nat.totient]
      congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨⟨hk1, hk2⟩, hcop⟩
        refine ⟨?_, hcop.symm⟩
        by_contra hge
        have hkeq : k = ps.prod := by omega
        subst hkeq; rw [Nat.coprime_self] at hcop; exact hP1 hcop
      · rintro ⟨hk, hcop⟩
        refine ⟨⟨?_, by omega⟩, hcop.symm⟩
        by_contra hk0
        have : k = 0 := by omega
        subst this; rw [Nat.coprime_zero_right] at hcop; exact hP1 hcop
  rw [htot_eq, totient_list_prod ps hnd hpr]

/-- General discrepancy theorem from a pure-kernel half-period certificate `checkHalfTree`. -/
theorem discrepancy_of_checkHalfTree (ps : List ℕ) (d : ℕ)
    (hnd : ps.Nodup) (hpr : ∀ p ∈ ps, Nat.Prime p) (hne : ps ≠ [])
    (h2d : ps.prod / 2 + 1 ≤ 2 ^ d)
    (hcheck : (checkHalfTree ps ps.prod (ps.map (· - 1)).prod d 1 (ps.prod / 2 + 2) 0).2 = true) :
    ∀ y : ℕ, |(coprimeCount y ps.toFinset : ℝ) -
      (y : ℝ) * ∏ p ∈ ps.toFinset, (1 - 1 / (p : ℝ))| ≤ DQ := by
  set P := ps.prod
  set phi := (ps.map (· - 1)).prod
  have hPpos : 0 < P := List.prod_pos fun q hq => (hpr q hq).pos
  have hP_dvd : ∀ p ∈ ps, p ∣ P := fun p hp => List.dvd_prod hp
  have hP_not_cop : coprimeList ps P = false := by
    cases ps with
    | nil => exact absurd rfl hne
    | cons p tl =>
      unfold coprimeList
      simp only [List.all_eq_false]
      refine ⟨p, by simp, ?_⟩
      simp [Nat.mod_eq_zero_of_dvd (hP_dvd p (by simp))]
  have hphi_eq : coprimePrefix ps P = phi := coprimePrefix_full_period ps hnd hpr
  have hprod_eq : (phi : ℝ) / (P : ℝ) = ∏ p ∈ ps.toFinset, (1 - 1 / (p : ℝ)) :=
    prod_one_sub_inv_of_list ps hnd hpr
  have hspec := (checkHalfTree_spec ps P phi d 1 (P / 2 + 2) (by omega)
    (by simpa [coprimePrefix_zero] using hcheck)).2
  have hrem : ∀ r < P,
      1001 * (phi * r) ≤ 1001 * (P * coprimePrefix ps r) + 3551 * P ∧
      1001 * (P * coprimePrefix ps r) ≤ 1001 * (phi * r) + 3551 * P := by
    intro r hr
    by_cases hr0 : r = 0
    · subst hr0; simp [coprimePrefix_zero]
    by_cases hlo : r ≤ P / 2 + 1
    · exact (hspec r (by omega) (by omega)).2
    · set k := P - r
      have hk1 : 1 ≤ k := by omega
      have hk2 : k < min (P / 2 + 2) (1 + 2 ^ d) := by omega
      have hsymm := coprimePrefix_symm ps P (k - 1) hP_dvd hP_not_cop (by omega)
      have hkr : P - 1 - (k - 1) = r := by omega
      rw [hkr, hphi_eq] at hsymm
      have hk_spec := (hspec k hk1 hk2).1
      have h1 : P * coprimePrefix ps r + P * coprimePrefix ps (k - 1) = P * phi := by
        rw [← mul_add, add_comm, hsymm]
      have h2 : phi * r + phi * k = P * phi := by
        have : r + k = P := by omega
        calc phi * r + phi * k = phi * (r + k) := by ring
          _ = phi * P := by rw [this]
          _ = P * phi := by ring
      omega
  intro y
  rw [← coprimePrefix_eq_coprimeCount, ← hprod_eq]
  set q := y / P
  set r := y % P
  have hy_eq : y = q * P + r := by
    have := Nat.div_add_mod y P
    rw [mul_comm] at this
    exact this.symm
  have hr_lt : r < P := Nat.mod_lt y hPpos
  have hpref : coprimePrefix ps y = q * phi + coprimePrefix ps r := by
    rw [hy_eq, coprimePrefix_add_mul ps P q r hP_dvd, hphi_eq]
  have hdiff : (coprimePrefix ps y : ℝ) - (y : ℝ) * ((phi : ℝ) / (P : ℝ)) =
      (coprimePrefix ps r : ℝ) - (r : ℝ) * ((phi : ℝ) / (P : ℝ)) := by
    rw [hpref, hy_eq]
    have hPne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hPpos.ne'
    push_cast
    field_simp [hPne]
    ring
  rw [hdiff, abs_le]
  have ⟨hb1, hb2⟩ := hrem r hr_lt
  have hb1R : (1001 : ℝ) * ((phi : ℝ) * (r : ℝ)) ≤
      1001 * ((P : ℝ) * (coprimePrefix ps r : ℝ)) + 3551 * (P : ℝ) := by exact_mod_cast hb1
  have hb2R : (1001 : ℝ) * ((P : ℝ) * (coprimePrefix ps r : ℝ)) ≤
      1001 * ((phi : ℝ) * (r : ℝ)) + 3551 * (P : ℝ) := by exact_mod_cast hb2
  have hPposR : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hPpos
  have hdiv_eq : 1001 * ((P : ℝ) * (coprimePrefix ps r : ℝ) - (phi : ℝ) * (r : ℝ)) / (P : ℝ) =
      1001 * ((coprimePrefix ps r : ℝ) - (r : ℝ) * ((phi : ℝ) / (P : ℝ))) := by
    field_simp [hPposR.ne']
  unfold DQ
  constructor
  · have h1 : -(3551 * (P : ℝ)) / (P : ℝ) ≤
        1001 * ((P : ℝ) * (coprimePrefix ps r : ℝ) - (phi : ℝ) * (r : ℝ)) / (P : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hPposR.le
    rw [hdiv_eq] at h1
    have hlhs : -(3551 * (P : ℝ)) / (P : ℝ) = -3551 := by field_simp [hPposR.ne']
    linarith
  · have h2 : 1001 * ((P : ℝ) * (coprimePrefix ps r : ℝ) - (phi : ℝ) * (r : ℝ)) / (P : ℝ) ≤
        3551 * (P : ℝ) / (P : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hPposR.le
    rw [hdiv_eq] at h2
    have hrhs : 3551 * (P : ℝ) / (P : ℝ) = 3551 := by field_simp [hPposR.ne']
    linarith

/-! ## Pure-Kernel `decide` Verification for `P = 30030` and All Nonempty Subsets of `Q5` -/

private lemma check_P30030 :
    (checkHalfTree [2, 3, 5, 7, 11, 13] 30030 5760 14 1 15017 0).2 = true := by decide

/-- Exact discrepancy bound for `P = 30030 = 2·3·5·7·11·13` (`κ = 192/1001`, `D_Q = 3551/1001`). -/
theorem period30030_discrepancy (y : ℕ) :
    |(coprimeCount y ({2, 3, 5, 7, 11, 13} : Finset ℕ) : ℝ) - kappa5 * (y : ℝ)| ≤ DQ := by
  have h := discrepancy_of_checkHalfTree [2, 3, 5, 7, 11, 13] 14
    (by decide) (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
    (by decide) (by decide) check_P30030 y
  have hset : ([2, 3, 5, 7, 11, 13] : List ℕ).toFinset = {2, 3, 5, 7, 11, 13} := by decide
  have hprod : ∏ p ∈ ({2, 3, 5, 7, 11, 13} : Finset ℕ), (1 - 1 / (p : ℝ)) = kappa5 := by
    unfold kappa5; norm_num
  rw [hset, hprod, mul_comm] at h
  exact h

/-- Mask-indexed subset list of `Q5 = [3, 5, 7, 11, 13]`. -/
def subsetListQ5 (mask : Fin 32) : List ℕ :=
  (if (mask.val >>> 0) % 2 == 1 then [3] else []) ++
  (if (mask.val >>> 1) % 2 == 1 then [5] else []) ++
  (if (mask.val >>> 2) % 2 == 1 then [7] else []) ++
  (if (mask.val >>> 3) % 2 == 1 then [11] else []) ++
  (if (mask.val >>> 4) % 2 == 1 then [13] else [])

private def depthForMask (m : Fin 32) : ℕ :=
  if m.val < 16 then 10 else if m.val < 31 then 12 else 13

private def checkOneMask (m : Fin 32) : Bool :=
  if m.val == 0 then true
  else
    let ps := subsetListQ5 m
    let P := ps.prod
    let phi := (ps.map (· - 1)).prod
    (checkHalfTree ps P phi (depthForMask m) 1 (P / 2 + 2) 0).2

private lemma check_Q5_part1 : ∀ i : Fin 16, checkOneMask ⟨i.val, by omega⟩ = true := by decide
private lemma check_Q5_part2 : ∀ i : Fin 8, checkOneMask ⟨16 + i.val, by omega⟩ = true := by decide
private lemma check_Q5_part3 : ∀ i : Fin 7, checkOneMask ⟨24 + i.val, by omega⟩ = true := by decide
private lemma check_Q5_part4 : checkOneMask ⟨31, by omega⟩ = true := by decide

private lemma check_all_Q5_masks (m : Fin 32) : checkOneMask m = true := by
  by_cases h1 : m.val < 16
  · simpa using check_Q5_part1 ⟨m.val, h1⟩
  by_cases h2 : m.val < 24
  · have h := check_Q5_part2 ⟨m.val - 16, by omega⟩
    have hm : (⟨16 + (m.val - 16), by omega⟩ : Fin 32) = m := Fin.ext (by dsimp; omega)
    rwa [hm] at h
  by_cases h3 : m.val < 31
  · have h := check_Q5_part3 ⟨m.val - 24, by omega⟩
    have hm : (⟨24 + (m.val - 24), by omega⟩ : Fin 32) = m := Fin.ext (by dsimp; omega)
    rwa [hm] at h
  · have hm : m = ⟨31, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hm]; exact check_Q5_part4

private lemma subsetListQ5_mem_iff : ∀ m : Fin 32,
    (∀ x, x ∈ subsetListQ5 m ↔
      (x = 3 ∧ (m.val >>> 0) % 2 = 1) ∨
      (x = 5 ∧ (m.val >>> 1) % 2 = 1) ∨
      (x = 7 ∧ (m.val >>> 2) % 2 = 1) ∨
      (x = 11 ∧ (m.val >>> 3) % 2 = 1) ∨
      (x = 13 ∧ (m.val >>> 4) % 2 = 1)) := by
  intro m x
  simp only [subsetListQ5, List.mem_append, List.mem_ite_nil_right, List.mem_singleton, beq_iff_eq]
  tauto

private def pack5 (b0 b1 b2 b3 b4 : Bool) : Fin 32 :=
  ⟨(if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
   (if b3 then 8 else 0) + (if b4 then 16 else 0), by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide⟩

private lemma pack5_bits : ∀ b0 b1 b2 b3 b4 : Bool,
    ((pack5 b0 b1 b2 b3 b4).val >>> 0) % 2 = 1 ↔ b0 = true := by decide
private lemma pack5_bit1 : ∀ b0 b1 b2 b3 b4 : Bool,
    ((pack5 b0 b1 b2 b3 b4).val >>> 1) % 2 = 1 ↔ b1 = true := by decide
private lemma pack5_bit2 : ∀ b0 b1 b2 b3 b4 : Bool,
    ((pack5 b0 b1 b2 b3 b4).val >>> 2) % 2 = 1 ↔ b2 = true := by decide
private lemma pack5_bit3 : ∀ b0 b1 b2 b3 b4 : Bool,
    ((pack5 b0 b1 b2 b3 b4).val >>> 3) % 2 = 1 ↔ b3 = true := by decide
private lemma pack5_bit4 : ∀ b0 b1 b2 b3 b4 : Bool,
    ((pack5 b0 b1 b2 b3 b4).val >>> 4) % 2 = 1 ↔ b4 = true := by decide

/-- Exact discrepancy bound `|c_S(y) - y * ∏_{p∈S}(1 - 1/p)| ≤ 3551/1001` for ALL `S ⊆ Q5`. -/
theorem subsetQ5_discrepancy {S : Finset ℕ} (hS : S ⊆ Q5) (y : ℕ) :
    |(coprimeCount y S : ℝ) - (y : ℝ) * ∏ p ∈ S, (1 - 1 / (p : ℝ))| ≤ DQ := by
  let b0 := decide (3 ∈ S)
  let b1 := decide (5 ∈ S)
  let b2 := decide (7 ∈ S)
  let b3 := decide (11 ∈ S)
  let b4 := decide (13 ∈ S)
  have hbit0 : ((pack5 b0 b1 b2 b3 b4).val >>> 0) % 2 = 1 ↔ 3 ∈ S :=
    (pack5_bits b0 b1 b2 b3 b4).trans decide_eq_true_iff
  have hbit1 : ((pack5 b0 b1 b2 b3 b4).val >>> 1) % 2 = 1 ↔ 5 ∈ S :=
    (pack5_bit1 b0 b1 b2 b3 b4).trans decide_eq_true_iff
  have hbit2 : ((pack5 b0 b1 b2 b3 b4).val >>> 2) % 2 = 1 ↔ 7 ∈ S :=
    (pack5_bit2 b0 b1 b2 b3 b4).trans decide_eq_true_iff
  have hbit3 : ((pack5 b0 b1 b2 b3 b4).val >>> 3) % 2 = 1 ↔ 11 ∈ S :=
    (pack5_bit3 b0 b1 b2 b3 b4).trans decide_eq_true_iff
  have hbit4 : ((pack5 b0 b1 b2 b3 b4).val >>> 4) % 2 = 1 ↔ 13 ∈ S :=
    (pack5_bit4 b0 b1 b2 b3 b4).trans decide_eq_true_iff
  generalize hm : pack5 b0 b1 b2 b3 b4 = m at hbit0 hbit1 hbit2 hbit3 hbit4
  clear hm b0 b1 b2 b3 b4
  have hSeq : S = (subsetListQ5 m).toFinset := by
    ext x
    rw [List.mem_toFinset, subsetListQ5_mem_iff m x, hbit0, hbit1, hbit2, hbit3, hbit4]
    constructor
    · intro hx
      have hxQ := hS hx
      simp only [Q5, Finset.mem_insert, Finset.mem_singleton] at hxQ
      rcases hxQ with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl ⟨rfl, hx⟩
      · exact Or.inr (Or.inl ⟨rfl, hx⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hx⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hx⟩)))
    · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact h
  rw [hSeq]
  by_cases hm0 : m.val = 0
  · have hnil : subsetListQ5 m = [] := by
      have : m = 0 := Fin.ext hm0
      rw [this]; rfl
    rw [hnil]; simp [coprimeCount_empty, DQ]; norm_num
  · have hm_ok := check_all_Q5_masks m
    simp only [checkOneMask, beq_iff_eq, hm0, ↓reduceIte] at hm_ok
    have hnd : ∀ k : Fin 32, (subsetListQ5 k).Nodup := by decide
    have hpr : ∀ k : Fin 32, ∀ p ∈ subsetListQ5 k, Nat.Prime p := by
      intro k p hp
      have hmem : p ∈ [3, 5, 7, 11, 13] := by
        have : ∀ j : Fin 32, ∀ q ∈ subsetListQ5 j, q ∈ [3, 5, 7, 11, 13] := by decide
        exact this k p hp
      simp at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hne : subsetListQ5 m ≠ [] := by
      have : ∀ k : Fin 32, k.val ≠ 0 → subsetListQ5 k ≠ [] := by decide
      exact this m hm0
    have h2d : (subsetListQ5 m).prod / 2 + 1 ≤ 2 ^ depthForMask m := by
      have : ∀ k : Fin 32, (subsetListQ5 k).prod / 2 + 1 ≤ 2 ^ depthForMask k := by decide
      exact this m
    exact discrepancy_of_checkHalfTree (subsetListQ5 m) (depthForMask m) (hnd m) (hpr m) hne h2d hm_ok y

/-- Unconditional Quadratic-Bonferroni pair bound instantiated with pure-kernel `subsetQ5_discrepancy`. -/
theorem quad_bonferroni_pair_bound_Q5 {u v x : ℕ} (hu : 0 < u) (hv : 0 < v) (hx : 0 < x)
    {c0 t : ℝ} (hc0 : 0 < c0) (ht : c0 ≤ t)
    (hwu : t ≤ quadBonfWeight x c0 u) (hwv : t ≤ quadBonfWeight x c0 v) :
    (x : ℝ) * t ^ 2 <
      (((Finset.Icc 1 x).filter fun k => Nat.Coprime k (u * v)).card : ℝ) :=
  quad_bonferroni_pair_bound (fun _ hS y => subsetQ5_discrepancy hS y) hu hv hx hc0 ht hwu hwv

end Erdos883
