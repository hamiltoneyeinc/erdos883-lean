module

public import Erdos883.Legendre
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Order.Filter.AtTopBot.Ring

public section

/-!
# Erdős Problem 883 — Part (ii) (Sárközy [Sa99])

Complete, elementary, axiom-clean proof of `erdos_883_part_ii`:
for every `l ≥ 1` and eventually all `n`, any `A ⊆ {1, ..., n}` with
`|A| > ⌊n/2⌋ + ⌊n/3⌋ - ⌊n/6⌋` contains a (non-induced) copy of `K_{1,l,l}`
in `coprimeGraph.induce A`.

Uses only standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

open scoped BigOperators
open Filter

namespace Erdos883

private lemma real_prod_le_prod {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ihs : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfga ihs hfs (hfa.trans hfga)

private lemma real_one_le_prod {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  have h := real_prod_le_prod (s := s) (f := fun _ => (1 : ℝ)) (g := f) (fun _ _ => by norm_num) hf
  simpa using h

/-! ## 1. Minimum-Degree Kővári–Sós–Turán & Graph Copy Construction -/

/-- Minimum-degree Kővári–Sós–Turán: if every `u ∈ U` has at least `d` neighbors in `V`
and `(l - 1) * Nat.choose V.card l < U.card * Nat.choose d l`, then there exist `l`-element
subsets `SU ⊆ U` and `TV ⊆ V` with `∀ u ∈ SU, ∀ v ∈ TV, adj u v`. -/
lemma exists_kll_of_min_deg {α : Type*} [DecidableEq α]
    (adj : α → α → Prop) [DecidableRel adj]
    (U V : Finset α) (l d : ℕ) (hl : 1 ≤ l)
    (hdeg : ∀ u ∈ U, d ≤ (V.filter fun v => adj u v).card)
    (hkst : (l - 1) * Nat.choose V.card l < U.card * Nat.choose d l) :
    ∃ SU TV : Finset α, SU ⊆ U ∧ TV ⊆ V ∧ SU.card = l ∧ TV.card = l ∧
      ∀ u ∈ SU, ∀ v ∈ TV, adj u v := by
  -- Double count pairs (u, T) with u ∈ U, T ∈ V.powersetCard l, ∀ v ∈ T, adj u v
  have h1 : U.card * Nat.choose d l ≤
      ∑ u ∈ U, ((V.powersetCard l).filter fun T => ∀ v ∈ T, adj u v).card := by
    calc U.card * Nat.choose d l
        = ∑ _u ∈ U, Nat.choose d l := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ U, ((V.powersetCard l).filter fun T => ∀ v ∈ T, adj u v).card := by
          apply Finset.sum_le_sum
          intro u hu
          have hsub : ((V.filter fun v => adj u v).powersetCard l) ⊆
              (V.powersetCard l).filter fun T => ∀ v ∈ T, adj u v := by
            intro T hT
            rw [Finset.mem_powersetCard] at hT
            rw [Finset.mem_filter, Finset.mem_powersetCard]
            refine ⟨⟨hT.1.trans (Finset.filter_subset _ _), hT.2⟩, ?_⟩
            intro v hv
            exact (Finset.mem_filter.mp (hT.1 hv)).2
          calc Nat.choose d l
              ≤ Nat.choose (V.filter fun v => adj u v).card l := Nat.choose_le_choose l (hdeg u hu)
            _ = ((V.filter fun v => adj u v).powersetCard l).card := (Finset.card_powersetCard l _).symm
            _ ≤ ((V.powersetCard l).filter fun T => ∀ v ∈ T, adj u v).card := Finset.card_le_card hsub
  have hswap :
      ∑ u ∈ U, ((V.powersetCard l).filter fun T => ∀ v ∈ T, adj u v).card =
      ∑ T ∈ V.powersetCard l, (U.filter fun u => ∀ v ∈ T, adj u v).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  have h2 : ∑ T ∈ V.powersetCard l, (l - 1) <
      ∑ T ∈ V.powersetCard l, (U.filter fun u => ∀ v ∈ T, adj u v).card := by
    rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, mul_comm, ← hswap]
    exact lt_of_lt_of_le hkst h1
  obtain ⟨TV, hTV_mem, hTV_lt⟩ := Finset.exists_lt_of_sum_lt h2
  rw [Finset.mem_powersetCard] at hTV_mem
  have hcard_ge : l ≤ (U.filter fun u => ∀ v ∈ TV, adj u v).card := by omega
  obtain ⟨SU, hSU_sub, hSU_card⟩ := Finset.exists_subset_card_eq hcard_ge
  refine ⟨SU, TV, hSU_sub.trans (Finset.filter_subset _ _), hTV_mem.1, hSU_card, hTV_mem.2, ?_⟩
  intro u hu v hv
  exact (Finset.mem_filter.mp (hSU_sub hu)).2 v hv

/-- Build a `SimpleGraph.IsContained` copy of `K_{1,l,l}` inside `coprimeGraph.induce A`
from an apex `a ∈ A` and disjoint `l`-sets `SU, TV ⊆ A \ {a}` with all cross-edges coprime. -/
lemma isContained_K1ll_of_sets {A : Finset ℕ} {l : ℕ} {a : ℕ} {SU TV : Finset ℕ}
    (ha : a ∈ A) (hSU : SU ⊆ A) (hTV : TV ⊆ A)
    (hSU_card : SU.card = l) (hTV_card : TV.card = l)
    (ha_SU : a ∉ SU) (ha_TV : a ∉ TV) (hdisj : Disjoint SU TV)
    (ha_U : ∀ u ∈ SU, Nat.Coprime a u)
    (ha_V : ∀ v ∈ TV, Nat.Coprime a v)
    (hUV : ∀ u ∈ SU, ∀ v ∈ TV, Nat.Coprime u v) :
    (SimpleGraph.completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (![1, l, l] i))).IsContained
      (coprimeGraph.induce (A : Set ℕ)) := by
  classical
  have eSU : Fin l ≃ {x // x ∈ SU} :=
    (Fintype.equivFinOfCardEq (by simp [hSU_card])).symm
  have eTV : Fin l ≃ {x // x ∈ TV} :=
    (Fintype.equivFinOfCardEq (by simp [hTV_card])).symm
  let f : (Σ i : Fin 3, Fin (![1, l, l] i)) → {x : ℕ // x ∈ (A : Set ℕ)} := fun p =>
    match p with
    | ⟨⟨0, _⟩, _⟩ => ⟨a, Finset.mem_coe.mpr ha⟩
    | ⟨⟨1, _⟩, j⟩ => ⟨(eSU j).1, Finset.mem_coe.mpr (hSU (eSU j).2)⟩
    | ⟨⟨2, _⟩, j⟩ => ⟨(eTV j).1, Finset.mem_coe.mpr (hTV (eTV j).2)⟩
  have hfinj : Function.Injective f := by
    rintro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ h
    have hv : (f ⟨⟨i₁, hi₁⟩, j₁⟩).1 = (f ⟨⟨i₂, hi₂⟩, j₂⟩).1 := congrArg Subtype.val h
    match i₁, i₂ with
    | 0, 0 =>
      have hj : j₁ = j₂ := Fin.ext (by
        have h1 := j₁.isLt; have h2 := j₂.isLt
        dsimp at h1 h2; omega)
      subst hj; rfl
    | 1, 1 =>
      have hj : eSU j₁ = eSU j₂ := Subtype.ext hv
      have := eSU.injective hj
      subst this; rfl
    | 2, 2 =>
      have hj : eTV j₁ = eTV j₂ := Subtype.ext hv
      have := eTV.injective hj
      subst this; rfl
    | 0, 1 => dsimp [f] at hv; exact absurd (hv.symm ▸ (eSU j₂).2) ha_SU
    | 1, 0 => dsimp [f] at hv; exact absurd (hv ▸ (eSU j₁).2) ha_SU
    | 0, 2 => dsimp [f] at hv; exact absurd (hv.symm ▸ (eTV j₂).2) ha_TV
    | 2, 0 => dsimp [f] at hv; exact absurd (hv ▸ (eTV j₁).2) ha_TV
    | 1, 2 => dsimp [f] at hv; exact absurd (hv.symm ▸ (eTV j₂).2) (Finset.disjoint_left.mp hdisj (eSU j₁).2)
    | 2, 1 => dsimp [f] at hv; exact absurd (hv ▸ (eTV j₁).2) (Finset.disjoint_left.mp hdisj (eSU j₂).2)
  refine ⟨⟨⟨f, ?_⟩, hfinj⟩⟩
  rintro ⟨⟨i₁, hi₁⟩, j₁⟩ ⟨⟨i₂, hi₂⟩, j₂⟩ hadj
  have hne : i₁ ≠ i₂ := by
    intro heq
    apply hadj
    exact Fin.ext heq
  change (coprimeGraph.induce (A : Set ℕ)).Adj (f ⟨⟨i₁, hi₁⟩, j₁⟩) (f ⟨⟨i₂, hi₂⟩, j₂⟩)
  rw [SimpleGraph.induce_adj]
  unfold coprimeGraph
  rw [SimpleGraph.fromRel_adj]
  have hvne : (f ⟨⟨i₁, hi₁⟩, j₁⟩).1 ≠ (f ⟨⟨i₂, hi₂⟩, j₂⟩).1 := by
    intro heq
    have := hfinj (Subtype.ext heq)
    exact hne (congrArg (fun x => x.1.1) this)
  refine ⟨hvne, Or.inl ?_⟩
  match i₁, i₂ with
  | 0, 1 => exact ha_U _ (eSU j₂).2
  | 1, 0 => exact (ha_U _ (eSU j₁).2).symm
  | 0, 2 => exact ha_V _ (eTV j₂).2
  | 2, 0 => exact (ha_V _ (eTV j₁).2).symm
  | 1, 2 => exact hUV _ (eSU j₁).2 _ (eTV j₂).2
  | 2, 1 => exact (hUV _ (eSU j₂).2 _ (eTV j₁).2).symm
  | 0, 0 => exact absurd rfl hne
  | 1, 1 => exact absurd rfl hne
  | 2, 2 => exact absurd rfl hne

/-! ## 2. Elementary 5-Line Bounds on `2^{ω(m)}` and `ρ(m)` (Zero PNT!) -/

/-- For any fixed `k ≥ 1`, `2^{ω(m)} ≤ 2^{2^k} · m^{1/k}` for all `m ≥ 1`. -/
lemma two_pow_omega_le {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : 0 < m) :
    (2 : ℝ) ^ m.primeFactors.card ≤ (2 : ℝ) ^ (2 ^ k) * (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
  set S_small := m.primeFactors.filter (· < 2 ^ k)
  set S_big := m.primeFactors.filter (fun p => ¬ p < 2 ^ k)
  have hcard : m.primeFactors.card = S_small.card + S_big.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
      Finset.filter_union_filter_not_eq]
  have hsmall_le : S_small.card ≤ 2 ^ k := by
    calc S_small.card ≤ (Finset.range (2 ^ k)).card := by
          apply Finset.card_le_card
          intro p hp
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
      _ = 2 ^ k := Finset.card_range _
  have hbig_prod_le : (∏ p ∈ S_big, (p : ℝ)) ≤ (m : ℝ) := by
    have hdvd : (∏ p ∈ S_big, p) ∣ m := by
      have h1 : (∏ p ∈ S_big, p) ∣ (∏ p ∈ m.primeFactors, p) :=
        Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
      exact h1.trans (Nat.prod_primeFactors_dvd m)
    have hnat : ∏ p ∈ S_big, p ≤ m := Nat.le_of_dvd hm hdvd
    have hcast : ((∏ p ∈ S_big, p : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_prod] using hcast
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hbig_pow : (2 : ℝ) ^ S_big.card ≤ (∏ p ∈ S_big, (p : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
    have hpow_k : ((2 : ℝ) ^ S_big.card) ^ k ≤ ∏ p ∈ S_big, (p : ℝ) := by
      calc ((2 : ℝ) ^ S_big.card) ^ k = ((2 : ℝ) ^ k) ^ S_big.card := by rw [← pow_mul, mul_comm, pow_mul]
        _ = ∏ _p ∈ S_big, ((2 : ℝ) ^ k) := by rw [Finset.prod_const]
        _ ≤ ∏ p ∈ S_big, (p : ℝ) := by
            apply real_prod_le_prod (fun _ _ => by positivity)
            intro p hp
            have hge : 2 ^ k ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
            exact_mod_cast hge
    have hnonneg : 0 ≤ ∏ p ∈ S_big, (p : ℝ) := Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _
    calc (2 : ℝ) ^ S_big.card
        = (((2 : ℝ) ^ S_big.card) ^ (k : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hkpos.ne', Real.rpow_one]
      _ = (((2 : ℝ) ^ S_big.card) ^ k) ^ ((1 : ℝ) / (k : ℝ)) := by rw [Real.rpow_natCast]
      _ ≤ (∏ p ∈ S_big, (p : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hpow_k (by positivity)
  rw [hcard, pow_add]
  have h1 : (2 : ℝ) ^ S_small.card ≤ (2 : ℝ) ^ (2 ^ k) := pow_le_pow_right₀ (by norm_num) hsmall_le
  have h2 : (2 : ℝ) ^ S_big.card ≤ (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
    hbig_pow.trans (Real.rpow_le_rpow (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)
      hbig_prod_le (by positivity))
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

/-- For any fixed `k ≥ 1`, there exists `C > 0` such that `C * m ^ (-1/k) ≤ rho m` for all `m ≥ 1`. -/
lemma rho_ge_const_rpow {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m → C * (m : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) ≤ rho m := by
  let B := 2 ^ k
  let C : ℝ := ∏ p ∈ (Finset.range B).filter Nat.Prime, (1 - 1 / (p : ℝ))
  have hC_pos : 0 < C := by
    apply Finset.prod_pos
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    rw [sub_pos, div_lt_one (by positivity)]; linarith
  refine ⟨C, hC_pos, fun m hm => ?_⟩
  rw [rho_eq_prod hm]
  set S_small := m.primeFactors.filter (· < B)
  set S_big := m.primeFactors.filter (fun p => ¬ p < B)
  have hpart : ∏ p ∈ m.primeFactors, (1 - 1 / (p : ℝ)) =
      (∏ p ∈ S_small, (1 - 1 / (p : ℝ))) * (∏ p ∈ S_big, (1 - 1 / (p : ℝ))) := by
    rw [← Finset.prod_union (Finset.disjoint_filter_filter_not _ _ _),
      Finset.filter_union_filter_not_eq]
  rw [hpart]
  have hsmall_ge : C ≤ ∏ p ∈ S_small, (1 - 1 / (p : ℝ)) := by
    have hsub : S_small ⊆ (Finset.range B).filter Nat.Prime := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_range.mpr hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
    dsimp only [C]
    rw [← Finset.prod_sdiff hsub]
    have hle1 : ∏ p ∈ ((Finset.range B).filter Nat.Prime) \ S_small, (1 - 1 / (p : ℝ)) ≤ 1 :=
      prod_one_sub_inv_le_one fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
    have hpos2 : 0 ≤ ∏ p ∈ S_small, (1 - 1 / (p : ℝ)) :=
      prod_one_sub_inv_nonneg fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    nlinarith
  have hbig_ge : (m : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) ≤ ∏ p ∈ S_big, (1 - 1 / (p : ℝ)) := by
    have hinv_le : (∏ p ∈ S_big, (1 - 1 / (p : ℝ)))⁻¹ ≤ (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
      rw [← Finset.prod_inv_distrib]
      have hterm : ∀ p ∈ S_big, (1 - 1 / (p : ℝ))⁻¹ ≤ (2 : ℝ) := by
        intro p hp
        have hpr : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
        have hpos : 0 < 1 - 1 / (p : ℝ) := by
          rw [sub_pos, div_lt_one (by positivity)]; linarith
        rw [inv_le_comm₀ hpos (by norm_num)]
        have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        linarith
      have h1 : ∏ p ∈ S_big, (1 - 1 / (p : ℝ))⁻¹ ≤ (2 : ℝ) ^ S_big.card := by
        calc ∏ p ∈ S_big, (1 - 1 / (p : ℝ))⁻¹
            ≤ ∏ _p ∈ S_big, (2 : ℝ) :=
              real_prod_le_prod (fun p hp => by
                have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
                have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
                exact inv_nonneg.mpr (by rw [sub_nonneg, div_le_one (by positivity)]; linarith)) hterm
          _ = (2 : ℝ) ^ S_big.card := Finset.prod_const _
      have hbig_prod_le : (∏ p ∈ S_big, (p : ℝ)) ≤ (m : ℝ) := by
        have hdvd : (∏ p ∈ S_big, p) ∣ m :=
          (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
            (Nat.prod_primeFactors_dvd m)
        have hnat : ∏ p ∈ S_big, p ≤ m := Nat.le_of_dvd hm hdvd
        have hcast : ((∏ p ∈ S_big, p : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnat
        simpa [Nat.cast_prod] using hcast
      have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
      have hpow_k : ((2 : ℝ) ^ S_big.card) ^ k ≤ ∏ p ∈ S_big, (p : ℝ) := by
        calc ((2 : ℝ) ^ S_big.card) ^ k = ((2 : ℝ) ^ k) ^ S_big.card := by rw [← pow_mul, mul_comm, pow_mul]
          _ = ∏ _p ∈ S_big, ((2 : ℝ) ^ k) := by rw [Finset.prod_const]
          _ ≤ ∏ p ∈ S_big, (p : ℝ) := by
              apply real_prod_le_prod (fun _ _ => by positivity)
              intro p hp
              have hge : 2 ^ k ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
              exact_mod_cast hge
      have h2 : (2 : ℝ) ^ S_big.card ≤ (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
        calc (2 : ℝ) ^ S_big.card
            = (((2 : ℝ) ^ S_big.card) ^ (k : ℝ)) ^ ((1 : ℝ) / (k : ℝ)) := by
                rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hkpos.ne', Real.rpow_one]
          _ = (((2 : ℝ) ^ S_big.card) ^ k) ^ ((1 : ℝ) / (k : ℝ)) := by rw [Real.rpow_natCast]
          _ ≤ (m : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
                Real.rpow_le_rpow (by positivity) (hpow_k.trans hbig_prod_le) (by positivity)
      exact h1.trans h2
    have hprod_pos : 0 < ∏ p ∈ S_big, (1 - 1 / (p : ℝ)) := by
      apply Finset.prod_pos
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [neg_div, Real.rpow_neg hm_pos.le]
    exact (inv_le_comm₀ hprod_pos (Real.rpow_pos_of_pos hm_pos _)).mp hinv_le
  exact mul_le_mul hsmall_ge hbig_ge (by positivity) (by
    exact prod_one_sub_inv_nonneg fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)

/-! ## 3. Elementary Helpers: Bernoulli, Telescoping, `exp` Upper Bound, Ceiling Folds -/

/-- Bernoulli inequality for finite products: `1 - ∑ f ≤ ∏ (1 - f)` when `0 ≤ f ≤ 1`. -/
lemma bernoulli_prod_one_sub {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ)
    (hf0 : ∀ x ∈ S, 0 ≤ f x) (hf1 : ∀ x ∈ S, f x ≤ 1) :
    1 - ∑ x ∈ S, f x ≤ ∏ x ∈ S, (1 - f x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have ih' := ih (fun x hx => hf0 x (Finset.mem_insert_of_mem hx))
      (fun x hx => hf1 x (Finset.mem_insert_of_mem hx))
    have hsum0 : 0 ≤ ∑ x ∈ s, f x :=
      Finset.sum_nonneg fun x hx => hf0 x (Finset.mem_insert_of_mem hx)
    nlinarith

/-- One-line rational upper bound `exp x ≤ (1 - x)⁻¹` for `x < 1`. -/
lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x)
    linarith
  rw [Real.exp_neg] at h1
  have hpos : 0 < 1 - x := by linarith
  exact (le_inv_comm₀ hpos (Real.exp_pos x)).mp h1

/-- Telescoping bound `∑_{m=a}^{b} 1/((m-1)*√m) ≤ 3 / √(a-1)` for `2 ≤ a`. -/
lemma sum_inv_pred_mul_sqrt_le {a b : ℕ} (ha : 2 ≤ a) :
    ∑ m ∈ Finset.Icc a b, (1 : ℝ) / (((m : ℝ) - 1) * Real.sqrt (m : ℝ)) ≤
      3 / Real.sqrt ((a : ℝ) - 1) := by
  by_cases hab : a ≤ b
  · have hterm : ∀ m ∈ Finset.Icc a b,
        (1 : ℝ) / (((m : ℝ) - 1) * Real.sqrt (m : ℝ)) ≤
          3 / Real.sqrt ((m : ℝ) - 1) - 3 / Real.sqrt (m : ℝ) := by
      intro m hm
      have hm2 : 2 ≤ m := ha.trans (Finset.mem_Icc.mp hm).1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      have hs1 : 0 < Real.sqrt ((m : ℝ) - 1) := Real.sqrt_pos.mpr hm1_pos
      have hs2 : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      have hsq1 : Real.sqrt ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) - 1) = (m : ℝ) - 1 :=
        Real.mul_self_sqrt hm1_pos.le
      have hsq2 : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) :=
        Real.mul_self_sqrt hm_pos.le
      have hdiff : (Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1)) *
          (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1)) = 1 := by
        nlinarith [hsq1, hsq2]
      have hratio : Real.sqrt (m : ℝ) ≤ 2 * Real.sqrt ((m : ℝ) - 1) := by
        have hsq : (m : ℝ) ≤ (2 * Real.sqrt ((m : ℝ) - 1)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hm1_pos.le]
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
          linarith
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
      have hsum_le : Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1) ≤ 3 * Real.sqrt ((m : ℝ) - 1) := by
        linarith
      have hrhs : 3 / Real.sqrt ((m : ℝ) - 1) - 3 / Real.sqrt (m : ℝ) =
          3 * (Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1)) /
            (Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ)) := by
        field_simp
      rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
      have hsub_pos : 0 < Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1) := by
        have hlt : (m : ℝ) - 1 < (m : ℝ) := by linarith
        exact sub_pos.mpr (Real.sqrt_lt_sqrt hm1_pos.le hlt)
      have h1 : (Real.sqrt (m : ℝ) + Real.sqrt ((m : ℝ) - 1)) *
          (Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1)) = 1 := by linarith
      have h2 : 1 ≤ 3 * Real.sqrt ((m : ℝ) - 1) * (Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1)) := by
        nlinarith
      have h3 : Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ) ≤
          ((m : ℝ) - 1) * Real.sqrt (m : ℝ) * (3 * (Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1))) := by
        calc Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ)
            = 1 * (Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ)) := by ring
          _ ≤ (3 * Real.sqrt ((m : ℝ) - 1) * (Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1))) *
              (Real.sqrt ((m : ℝ) - 1) * Real.sqrt (m : ℝ)) := by
                exact mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = ((Real.sqrt ((m : ℝ) - 1) * Real.sqrt ((m : ℝ) - 1)) * Real.sqrt (m : ℝ)) *
              (3 * (Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1))) := by ring
          _ = ((m : ℝ) - 1) * Real.sqrt (m : ℝ) *
              (3 * (Real.sqrt (m : ℝ) - Real.sqrt ((m : ℝ) - 1))) := by rw [hsq1]
      linarith
    calc ∑ m ∈ Finset.Icc a b, (1 : ℝ) / (((m : ℝ) - 1) * Real.sqrt (m : ℝ))
        ≤ ∑ m ∈ Finset.Icc a b, (3 / Real.sqrt ((m : ℝ) - 1) - 3 / Real.sqrt (m : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 3 / Real.sqrt ((a : ℝ) - 1) - 3 / Real.sqrt (b : ℝ) := by
          clear hterm
          induction b, hab using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            rw [Finset.sum_Icc_succ_top (by omega : a ≤ k + 1), ih]
            push_cast
            have hsub : (k : ℝ) + 1 - 1 = (k : ℝ) := by ring
            rw [hsub]
            ring
      _ ≤ 3 / Real.sqrt ((a : ℝ) - 1) := by
          have : 0 ≤ 3 / Real.sqrt (b : ℝ) := by positivity
          linarith
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty]
    positivity

/-- Tail factor `(1 + 1/(p-1))^k - 1 ≤ C / (p-1)` from its value at `M`. -/
lemma pow_one_add_inv_pred_sub_one_le {k M : ℕ} {C : ℝ} (hM : 2 ≤ M)
    (hC : ∑ i ∈ Finset.range k, (1 + 1 / ((M : ℝ) - 1)) ^ i ≤ C)
    {p : ℕ} (hp : M ≤ p) :
    (1 + 1 / ((p : ℝ) - 1)) ^ k - 1 ≤ C / ((p : ℝ) - 1) := by
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hM.trans hp
    linarith
  have hM1_pos : (0 : ℝ) < (M : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have ht_le : 1 / ((p : ℝ) - 1) ≤ 1 / ((M : ℝ) - 1) :=
    one_div_le_one_div_of_le hM1_pos (by
      have : (M : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith)
  have hgeom : (1 + 1 / ((p : ℝ) - 1)) ^ k - 1 =
      (1 / ((p : ℝ) - 1)) * ∑ i ∈ Finset.range k, (1 + 1 / ((p : ℝ) - 1)) ^ i := by
    have h := geom_sum_mul (1 + 1 / ((p : ℝ) - 1)) k
    linarith
  rw [hgeom]
  have hsum_le : ∑ i ∈ Finset.range k, (1 + 1 / ((p : ℝ) - 1)) ^ i ≤ C := by
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hC
    exact pow_le_pow_left₀ (by positivity) (by linarith) i
  calc (1 / ((p : ℝ) - 1)) * ∑ i ∈ Finset.range k, (1 + 1 / ((p : ℝ) - 1)) ^ i
      ≤ (1 / ((p : ℝ) - 1)) * C := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = C / ((p : ℝ) - 1) := by ring

/-- Scaled integer upper bound on `∏_{p ∈ ps} (1 + ((p/(p-1))^k - 1)/p)` via ceiling fold. -/
private def prodUbStep (k p acc : ℕ) : ℕ :=
  let den := p * (p - 1) ^ k
  let num := den + p ^ k - (p - 1) ^ k
  (acc * num + den - 1) / den

private def prodUbList (k scale : ℕ) (ps : List ℕ) : ℕ :=
  ps.foldl (fun acc p => prodUbStep k p acc) scale

private lemma prodUbStep_spec {k p acc : ℕ} (hp : 2 ≤ p) :
    ((acc : ℝ) * (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ))) ≤ (prodUbStep k p acc : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hinv : (1 - 1 / (p : ℝ))⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
    field_simp
  have hfac : 1 + ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ) =
      (((p : ℝ) * ((p : ℝ) - 1) ^ k + (p : ℝ) ^ k - ((p : ℝ) - 1) ^ k) /
        ((p : ℝ) * ((p : ℝ) - 1) ^ k)) := by
    rw [hinv, div_pow]
    have hpow_ne : ((p : ℝ) - 1) ^ k ≠ 0 := pow_ne_zero k hp1_pos.ne'
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
    field_simp
    ring
  rw [hfac]
  set den : ℕ := p * (p - 1) ^ k
  set num : ℕ := den + p ^ k - (p - 1) ^ k
  have hden_pos : 0 < den := Nat.mul_pos (by omega) (pow_pos (by omega) k)
  have hpow_le : (p - 1) ^ k ≤ p ^ k := Nat.pow_le_pow_left (by omega) k
  have hsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p)]; simp
  have hnum_cast : (num : ℝ) = (p : ℝ) * ((p : ℝ) - 1) ^ k + (p : ℝ) ^ k - ((p : ℝ) - 1) ^ k := by
    have h2 : (p - 1) ^ k ≤ den + p ^ k := le_trans hpow_le (Nat.le_add_left _ _)
    rw [show num = den + p ^ k - (p - 1) ^ k from rfl, Nat.cast_sub h2, Nat.cast_add]
    simp only [den, Nat.cast_mul, Nat.cast_pow, hsub]
  have hden_cast : (den : ℝ) = (p : ℝ) * ((p : ℝ) - 1) ^ k := by
    simp only [den, Nat.cast_mul, Nat.cast_pow, hsub]
  rw [← hnum_cast, ← hden_cast]
  have hceil : acc * num ≤ ((acc * num + den - 1) / den) * den := by
    have hmod := Nat.div_add_mod (acc * num + den - 1) den
    have hlt := Nat.mod_lt (acc * num + den - 1) hden_pos
    rw [mul_comm] at hmod
    omega
  have hceil_r : (acc : ℝ) * (num : ℝ) ≤ ((prodUbStep k p acc : ℕ) : ℝ) * (den : ℝ) := by
    exact_mod_cast hceil
  have hden_rpos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos
  calc (acc : ℝ) * ((num : ℝ) / (den : ℝ))
      = ((acc : ℝ) * (num : ℝ)) / (den : ℝ) := by ring
    _ ≤ (((prodUbStep k p acc : ℕ) : ℝ) * (den : ℝ)) / (den : ℝ) :=
        div_le_div_of_nonneg_right hceil_r hden_rpos.le
    _ = (prodUbStep k p acc : ℝ) := by field_simp

private lemma prodUbList_spec (k : ℕ) (ps : List ℕ) (hps : ∀ p ∈ ps, 2 ≤ p) :
    ∀ acc : ℕ, (acc : ℝ) * (ps.map fun (p : ℕ) => 1 + ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ)).prod ≤
      (prodUbList k acc ps : ℝ) := by
  induction ps with
  | nil => intro acc; simp [prodUbList]
  | cons p tl ih =>
    intro acc
    simp only [prodUbList, List.foldl_cons, List.map_cons, List.prod_cons]
    have hstep := prodUbStep_spec (k := k) (p := p) (acc := acc) (hps p (by simp))
    have hnonneg : 0 ≤ (tl.map fun (q : ℕ) => 1 + ((1 - 1 / (q : ℝ))⁻¹ ^ k - 1) / (q : ℝ)).prod := by
      apply List.prod_nonneg
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hps q (List.mem_cons_of_mem p hq)
      have h1 : (1 : ℝ) ≤ (1 - 1 / (q : ℝ))⁻¹ := by
        rw [one_le_inv₀ (by rw [sub_pos, div_lt_one (by positivity)]; linarith)]
        have : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
        linarith
      have h2 : (1 : ℝ) ≤ (1 - 1 / (q : ℝ))⁻¹ ^ k := one_le_pow₀ h1
      have : 0 ≤ ((1 - 1 / (q : ℝ))⁻¹ ^ k - 1) / (q : ℝ) := div_nonneg (by linarith) (by positivity)
      linarith
    calc (acc : ℝ) * ((1 + ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ)) *
            (tl.map fun (q : ℕ) => 1 + ((1 - 1 / (q : ℝ))⁻¹ ^ k - 1) / (q : ℝ)).prod)
        = ((acc : ℝ) * (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ))) *
            (tl.map fun (q : ℕ) => 1 + ((1 - 1 / (q : ℝ))⁻¹ ^ k - 1) / (q : ℝ)).prod := by ring
      _ ≤ (prodUbStep k p acc : ℝ) *
            (tl.map fun (q : ℕ) => 1 + ((1 - 1 / (q : ℝ))⁻¹ ^ k - 1) / (q : ℝ)).prod :=
          mul_le_mul_of_nonneg_right hstep hnonneg
      _ ≤ (prodUbList k (prodUbStep k p acc) tl : ℝ) :=
          ih (fun q hq => hps q (List.mem_cons_of_mem p hq)) (prodUbStep k p acc)

/-- Fast O(√n) primality check (at most 10 recursion steps for n < 300!). -/
private def noDivUpTo (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
      if d * d > n then true
      else if n % d == 0 then false
      else noDivUpTo n fuel (d + 2)

private def isPrimeFast (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 then true
  else if n % 2 == 0 then false
  else noDivUpTo n 20 3

private lemma noDivUpTo_of_prime {n : ℕ} (hn : n.Prime) :
    ∀ fuel d, 2 ≤ d → noDivUpTo n fuel d = true := by
  intro fuel
  induction fuel with
  | zero => intro d _; rfl
  | succ f ih =>
    intro d hd
    simp only [noDivUpTo]
    split_ifs with h1 h2
    · rfl
    · exfalso
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2)
      rcases hn.eq_one_or_self_of_dvd d hdvd with h_one | h_self
      · omega
      · subst h_self
        have : 2 * d ≤ d * d := Nat.mul_le_mul_right d hn.two_le
        omega
    · exact ih (d + 2) (by omega)

private lemma isPrimeFast_of_prime {n : ℕ} (hn : n.Prime) : isPrimeFast n = true := by
  unfold isPrimeFast
  split_ifs with h1 h2 h3
  · exact absurd hn.two_le (by omega)
  · rfl
  · exfalso
    have h2n : 2 ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h3)
    rcases hn.eq_one_or_self_of_dvd 2 h2n with h | h
    · omega
    · exact h2 (beq_iff_eq.mpr h.symm)
  · exact noDivUpTo_of_prime hn 20 3 (by omega)

private lemma isPrimeFast_two_le {n : ℕ} (h : isPrimeFast n = true) : 2 ≤ n := by
  by_contra hlt
  unfold isPrimeFast at h
  rw [if_pos (by omega)] at h
  cases h

private def primesInIcoList (lo hi : ℕ) : List ℕ :=
  ((List.range (hi - lo)).map (lo + ·)).filter isPrimeFast

private lemma primesInIcoList_nodup (lo hi : ℕ) : (primesInIcoList lo hi).Nodup := by
  refine List.Nodup.filter _ (List.Nodup.map (fun a b h => by omega) List.nodup_range)

private lemma primesIco_subset_toFinset (lo hi : ℕ) :
    (Finset.Ico lo hi).filter Nat.Prime ⊆ (primesInIcoList lo hi).toFinset := by
  intro p hp
  simp only [primesInIcoList, List.mem_toFinset, List.mem_filter, List.mem_map, List.mem_range,
    Finset.mem_filter, Finset.mem_Ico] at hp ⊢
  exact ⟨⟨p - lo, by omega, by omega⟩, isPrimeFast_of_prime hp.2⟩

private lemma prod_primesIco_le_of_prodUb {k lo hi scale bound : ℕ} (hs : 0 < scale)
    (hcheck : prodUbList k scale (primesInIcoList lo hi) ≤ bound) :
    ∏ p ∈ (Finset.Ico lo hi).filter Nat.Prime,
        (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ)) ≤ (bound : ℝ) / (scale : ℝ) := by
  have hps : ∀ p ∈ primesInIcoList lo hi, 2 ≤ p := by
    intro p hp
    simp only [primesInIcoList, List.mem_filter] at hp
    exact isPrimeFast_two_le hp.2
  have hsub_le : ∏ p ∈ (Finset.Ico lo hi).filter Nat.Prime,
        (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ)) ≤
      ∏ p ∈ (primesInIcoList lo hi).toFinset,
        (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ)) := by
    rw [← Finset.prod_sdiff (primesIco_subset_toFinset lo hi)]
    have hge1 : 1 ≤ ∏ p ∈ (primesInIcoList lo hi).toFinset \ ((Finset.Ico lo hi).filter Nat.Prime),
        (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ)) := by
      apply real_one_le_prod
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast hps p (List.mem_toFinset.mp (Finset.mem_sdiff.mp hp).1)
      have h1 : (1 : ℝ) ≤ (1 - 1 / (p : ℝ))⁻¹ := by
        rw [one_le_inv₀ (by rw [sub_pos, div_lt_one (by positivity)]; linarith)]
        have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
        linarith
      have h2 : (1 : ℝ) ≤ (1 - 1 / (p : ℝ))⁻¹ ^ k := one_le_pow₀ h1
      have : 0 ≤ ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ) := div_nonneg (by linarith) (by positivity)
      linarith
    have hpos : 0 ≤ ∏ p ∈ (Finset.Ico lo hi).filter Nat.Prime,
        (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ)) := by
      apply Finset.prod_nonneg
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
      have h1 : (1 : ℝ) ≤ (1 - 1 / (p : ℝ))⁻¹ := by
        rw [one_le_inv₀ (by rw [sub_pos, div_lt_one (by positivity)]; linarith)]
        have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
        linarith
      have h2 : (1 : ℝ) ≤ (1 - 1 / (p : ℝ))⁻¹ ^ k := one_le_pow₀ h1
      have : 0 ≤ ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ) := div_nonneg (by linarith) (by positivity)
      linarith
    nlinarith
  refine hsub_le.trans ?_
  rw [List.prod_toFinset _ (primesInIcoList_nodup lo hi)]
  have h1 := prodUbList_spec k (primesInIcoList lo hi) hps scale
  have h2 : (prodUbList k scale (primesInIcoList lo hi) : ℝ) ≤ (bound : ℝ) := by exact_mod_cast hcheck
  have h3 : (scale : ℝ) * ((primesInIcoList lo hi).map fun (p : ℕ) =>
      1 + ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ)).prod ≤ (bound : ℝ) := h1.trans h2
  have hs_pos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hs
  rw [le_div_iff₀ hs_pos, mul_comm]
  exact h3

/-- Scaled integer upper bound on `∑_{p ∈ Ico lo hi, prime} 1/p^2`. -/
private def sumInvSqUbList (scale : ℕ) (ps : List ℕ) : ℕ :=
  ps.foldl (fun acc p => acc + (scale + p * p - 1) / (p * p)) 0

private lemma sumInvSqUbList_spec (scale : ℕ) (ps : List ℕ) (hps : ∀ p ∈ ps, 1 ≤ p) :
    ∀ acc : ℕ, (acc : ℝ) + (scale : ℝ) * (ps.map fun (p : ℕ) => (1 : ℝ) / ((p : ℝ) ^ 2)).sum ≤
      ((ps.foldl (fun a p => a + (scale + p * p - 1) / (p * p)) acc : ℕ) : ℝ) := by
  induction ps with
  | nil => intro acc; simp
  | cons p tl ih =>
    intro acc
    rw [List.foldl_cons, List.map_cons, List.sum_cons]
    have hp1 : 1 ≤ p := hps p (by simp)
    have hpp : 0 < p * p := Nat.mul_pos hp1 hp1
    have hceil : scale ≤ ((scale + p * p - 1) / (p * p)) * (p * p) := by
      have hmod := Nat.div_add_mod (scale + p * p - 1) (p * p)
      have hlt := Nat.mod_lt (scale + p * p - 1) hpp
      rw [mul_comm] at hmod
      omega
    have hstep : (scale : ℝ) * (1 / ((p : ℝ) ^ 2)) ≤ (((scale + p * p - 1) / (p * p) : ℕ) : ℝ) := by
      have hcr : (scale : ℝ) ≤ (((scale + p * p - 1) / (p * p) : ℕ) : ℝ) * ((p : ℝ) ^ 2) := by
        have : (scale : ℝ) ≤ (((scale + p * p - 1) / (p * p) : ℕ) : ℝ) * ((p * p : ℕ) : ℝ) := by
          exact_mod_cast hceil
        simpa [sq, Nat.cast_mul] using this
      have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
      calc (scale : ℝ) * (1 / ((p : ℝ) ^ 2)) = (scale : ℝ) / ((p : ℝ) ^ 2) := by ring
        _ ≤ _ := (div_le_iff₀ hp2_pos).mpr hcr
    have hih := ih (fun q hq => hps q (List.mem_cons_of_mem p hq)) (acc + (scale + p * p - 1) / (p * p))
    push_cast at hih ⊢
    linarith

private lemma sum_inv_sq_primesIco_le {lo hi scale bound : ℕ} (hs : 0 < scale)
    (hcheck : sumInvSqUbList scale (primesInIcoList lo hi) ≤ bound) :
    ∑ p ∈ (Finset.Ico lo hi).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
      (bound : ℝ) / (scale : ℝ) := by
  have hsub_le : ∑ p ∈ (Finset.Ico lo hi).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
      ∑ p ∈ (primesInIcoList lo hi).toFinset, (1 : ℝ) / ((p : ℝ) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (primesIco_subset_toFinset lo hi) fun _ _ _ => by positivity
  refine hsub_le.trans ?_
  rw [List.sum_toFinset _ (primesInIcoList_nodup lo hi)]
  have hps : ∀ p ∈ primesInIcoList lo hi, 1 ≤ p := by
    intro p hp
    simp only [primesInIcoList, List.mem_filter] at hp
    have := isPrimeFast_two_le hp.2; omega
  have h1 := sumInvSqUbList_spec scale (primesInIcoList lo hi) hps 0
  simp only [Nat.cast_zero, zero_add] at h1
  change (scale : ℝ) * ((primesInIcoList lo hi).map fun (p : ℕ) => (1 : ℝ) / ((p : ℝ) ^ 2)).sum ≤
      (sumInvSqUbList scale (primesInIcoList lo hi) : ℝ) at h1
  have h2 : (sumInvSqUbList scale (primesInIcoList lo hi) : ℝ) ≤ (bound : ℝ) := by exact_mod_cast hcheck
  have h3 : (scale : ℝ) * ((primesInIcoList lo hi).map fun (p : ℕ) => (1 : ℝ) / ((p : ℝ) ^ 2)).sum ≤
      (bound : ℝ) := h1.trans h2
  have hs_pos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hs
  rw [le_div_iff₀ hs_pos, mul_comm]
  exact h3

private lemma coprimeCount_nat_legendre_le {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hne : P.Nonempty) (n : ℕ) :
    |(coprimeCount n P : ℝ) - (n : ℝ) * ∏ p ∈ P, (1 - 1 / (p : ℝ))| ≤ (2 : ℝ) ^ P.card := by
  have hlt := coprimeCount_nat_legendre hP hne n
  have hle : (2 : ℝ) ^ (P.card - 1) ≤ (2 : ℝ) ^ P.card :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  exact hlt.le.trans hle

/-! ## 4. Unified `k`-th Moment Rankin Bound (Zero PNT!) -/

/-- Exact bijection: multiples of `d` in `coprimeCount n B` equal `coprimeCount (n / d) B`
when `d` is positive and coprime to every prime in `B`. -/
lemma card_coprime_filter_dvd {n d : ℕ} {B : Finset ℕ} (hd : 0 < d)
    (hB : ∀ p ∈ B, Nat.Prime p) (hcop : ∀ p ∈ B, ¬ p ∣ d) :
    (((Finset.Icc 1 n).filter fun x => (∀ p ∈ B, ¬ p ∣ x) ∧ d ∣ x).card) =
      coprimeCount (n / d) B := by
  unfold coprimeCount
  refine Finset.card_bij (fun x _ => x / d) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
    obtain ⟨⟨hx1, hxn⟩, hB_x, hdx⟩ := hx
    refine ⟨⟨Nat.div_pos (Nat.le_of_dvd hx1 hdx) hd, Nat.div_le_div_right hxn⟩, ?_⟩
    intro p hp hpd
    exact hB_x p hp (hpd.trans (Nat.div_dvd_of_dvd hdx))
  · intro x₁ hx₁ x₂ hx₂ heq
    have hd1 : d ∣ x₁ := (Finset.mem_filter.mp hx₁).2.2
    have hd2 : d ∣ x₂ := (Finset.mem_filter.mp hx₂).2.2
    calc x₁ = d * (x₁ / d) := (Nat.mul_div_cancel' hd1).symm
      _ = d * (x₂ / d) := by rw [heq]
      _ = x₂ := Nat.mul_div_cancel' hd2
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_Icc] at hy
    obtain ⟨⟨hy1, hyn⟩, hBy⟩ := hy
    refine ⟨d * y, ?_, Nat.mul_div_cancel_left y hd⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hd.ne' (by omega)), ?_⟩, ?_, dvd_mul_right d y⟩
    · exact (Nat.le_div_iff_mul_le hd).mp hyn |> fun h => by rwa [mul_comm] at h
    · intro p hp hpd
      have hpr := hB p hp
      rcases hpr.dvd_mul.mp hpd with h1 | h2
      · exact hcop p hp h1
      · exact hBy p hp h2

/-- General `k`-th moment Rankin bound on `{x ∈ Icc 1 n : ∀ p ∈ B, ¬ p ∣ x, rho x ≤ t}`. -/
theorem rankin_moment_bound {B : Finset ℕ} (hB_prime : ∀ p ∈ B, Nat.Prime p) (hB_ne : B.Nonempty)
    {k M : ℕ} (_hk : 1 ≤ k) (hM : 2 ≤ M) (_hB_lt : ∀ p ∈ B, p < M)
    {C : ℝ} (hC0 : 0 ≤ C) (hC_lt : C < (M : ℝ) - 1)
    (hC_tail : ∑ i ∈ Finset.range k, (1 + 1 / ((M : ℝ) - 1)) ^ i ≤ C) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ n : ℕ, ∀ t : ℝ, 0 < t →
      ((((Finset.Icc 1 n).filter fun x => (∀ p ∈ B, ¬ p ∣ x) ∧ rho x ≤ t).card : ℝ) ≤
        t ^ k * ((∏ p ∈ B, (1 - 1 / (p : ℝ))) *
          (∏ p ∈ ((Finset.range M).filter fun p => p.Prime ∧ p ∉ B),
            (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ k - 1) / (p : ℝ))) *
          (1 - C / ((M : ℝ) - 1))⁻¹ * (n : ℝ) + E * Real.sqrt (n : ℝ))) := by
  let g : ℕ → ℝ := fun p => (1 - 1 / (p : ℝ))⁻¹ ^ k - 1
  have hg_nonneg : ∀ p : ℕ, p.Prime → 0 ≤ g p := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hinv : 1 ≤ (1 - 1 / (p : ℝ))⁻¹ := by
      rw [one_le_inv₀ (by rw [sub_pos, div_lt_one (by positivity)]; linarith)]
      have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      linarith
    have := one_le_pow₀ (n := k) hinv
    dsimp [g]; linarith
  let P_small := (Finset.range M).filter fun p => p.Prime ∧ p ∉ B
  let E_err : ℝ := (2 : ℝ) ^ B.card *
    (∏ p ∈ P_small, (1 + g p / Real.sqrt (p : ℝ))) *
    Real.exp (3 * C / Real.sqrt ((M : ℝ) - 1))
  have hE_nonneg : 0 ≤ E_err := by
    apply mul_nonneg (mul_nonneg (by positivity) _) (Real.exp_pos _).le
    apply Finset.prod_nonneg
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).2.1
    have := hg_nonneg p hpr
    positivity
  refine ⟨E_err, hE_nonneg, fun n t ht => ?_⟩
  let X_B := (Finset.Icc 1 n).filter fun x => ∀ p ∈ B, ¬ p ∣ x
  let X_bad := (Finset.Icc 1 n).filter fun x => (∀ p ∈ B, ¬ p ∣ x) ∧ rho x ≤ t
  -- Step 1: Markov with (rho x)⁻¹ ^ k
  have hmarkov : (X_bad.card : ℝ) ≤ t ^ k * ∑ x ∈ X_B, (rho x)⁻¹ ^ k := by
    have h1 : (X_bad.card : ℝ) ≤ ∑ x ∈ X_bad, t ^ k * (rho x)⁻¹ ^ k := by
      calc (X_bad.card : ℝ) = ∑ _x ∈ X_bad, (1 : ℝ) := by simp
        _ ≤ ∑ x ∈ X_bad, t ^ k * (rho x)⁻¹ ^ k := by
            apply Finset.sum_le_sum
            intro x hx
            have hx1 : 0 < x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
            have hrho_pos : 0 < rho x := rho_pos hx1
            have hrho_le : rho x ≤ t := (Finset.mem_filter.mp hx).2.2
            have hdiv : 1 ≤ t * (rho x)⁻¹ := by
              rw [← div_eq_mul_inv, one_le_div hrho_pos]; exact hrho_le
            calc (1 : ℝ) = 1 ^ k := by simp
              _ ≤ (t * (rho x)⁻¹) ^ k := pow_le_pow_left₀ (by norm_num) hdiv k
              _ = t ^ k * (rho x)⁻¹ ^ k := mul_pow _ _ _
    rw [← Finset.mul_sum] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [X_bad, X_B, Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.1⟩
    · intro x _ _
      exact pow_nonneg (inv_nonneg.mpr (by
        by_cases hx0 : x = 0
        · simp [rho, hx0]
        · exact (rho_pos (Nat.pos_of_ne_zero hx0)).le)) k
  -- Step 2: Expand (rho x)⁻¹ ^ k = ∑ S ⊆ x.primeFactors, ∏ p ∈ S, g p
  let P_n := (Finset.Icc 1 n).filter fun p => p.Prime ∧ p ∉ B
  have hsum_expand : ∑ x ∈ X_B, (rho x)⁻¹ ^ k ≤
      ∑ S ∈ P_n.powerset, (∏ p ∈ S, g p) * ((X_B.filter fun x => (∏ p ∈ S, p) ∣ x).card : ℝ) := by
    have hpt : ∀ x ∈ X_B, (rho x)⁻¹ ^ k =
        ∑ S ∈ P_n.powerset, if (∏ p ∈ S, p) ∣ x then ∏ p ∈ S, g p else 0 := by
      intro x hx
      have hx_mem := Finset.mem_filter.mp hx
      have hx_pos : 0 < x := (Finset.mem_Icc.mp hx_mem.1).1
      have hx_le : x ≤ n := (Finset.mem_Icc.mp hx_mem.1).2
      rw [rho_eq_prod hx_pos, ← Finset.prod_inv_distrib, ← Finset.prod_pow]
      have h1add : ∏ p ∈ x.primeFactors, (1 - 1 / (p : ℝ))⁻¹ ^ k =
          ∏ p ∈ x.primeFactors, (1 + g p) := by
        apply Finset.prod_congr rfl; intro p _; dsimp [g]; ring
      rw [h1add, Finset.prod_one_add]
      have hpf_sub : x.primeFactors ⊆ P_n := by
        intro p hp
        simp only [P_n, Finset.mem_filter, Finset.mem_Icc]
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hdvd := Nat.dvd_of_mem_primeFactors hp
        refine ⟨⟨hpr.one_lt.le, (Nat.le_of_dvd hx_pos hdvd).trans hx_le⟩, hpr, ?_⟩
        intro hpB
        exact hx_mem.2 p hpB hdvd
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext S
        simp only [Finset.mem_powerset, Finset.mem_filter]
        constructor
        · intro hS
          refine ⟨hS.trans hpf_sub, ?_⟩
          exact (Finset.prod_dvd_prod_of_subset _ _ _ hS).trans (Nat.prod_primeFactors_dvd x)
        · rintro ⟨hSP, hdvd⟩
          intro p hpS
          have hpr := (Finset.mem_filter.mp (hSP hpS)).2.1
          have hpx : p ∣ x := (Finset.dvd_prod_of_mem _ hpS).trans hdvd
          exact Nat.mem_primeFactors.mpr ⟨hpr, hpx, hx_pos.ne'⟩
      · intro _ _; rfl
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro S _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Step 3: Bound each divisor count via Legendre + √(n/d)
  have hdiv_bound : ∀ S ∈ P_n.powerset,
      (∏ p ∈ S, g p) * ((X_B.filter fun x => (∏ p ∈ S, p) ∣ x).card : ℝ) ≤
        (∏ p ∈ B, (1 - 1 / (p : ℝ))) * (n : ℝ) * (∏ p ∈ S, (g p / (p : ℝ))) +
        (2 : ℝ) ^ B.card * Real.sqrt (n : ℝ) * (∏ p ∈ S, (g p / Real.sqrt (p : ℝ))) := by
    intro S hS
    have hSP : S ⊆ P_n := Finset.mem_powerset.mp hS
    have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp (hSP hp)).2.1
    have hgS_nonneg : 0 ≤ ∏ p ∈ S, g p :=
      Finset.prod_nonneg fun p hp => hg_nonneg p (hS_prime p hp)
    set d := ∏ p ∈ S, p
    have hd_pos : 0 < d := Finset.prod_pos fun p hp => (hS_prime p hp).pos
    have hcop : ∀ p ∈ B, ¬ p ∣ d := by
      intro p hpB hpd
      have hpr := hB_prime p hpB
      obtain ⟨q, hqS, hpq⟩ := (hpr.prime.dvd_finsetProd_iff id).mp hpd
      have hqpr := hS_prime q hqS
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hqpr).mp hpq
      exact (Finset.mem_filter.mp (hSP hqS)).2.2 (heq ▸ hpB)
    have hcard_eq : (X_B.filter fun x => d ∣ x).card = coprimeCount (n / d) B := by
      have heq : X_B.filter (fun x => d ∣ x) =
          (Finset.Icc 1 n).filter fun x => (∀ p ∈ B, ¬ p ∣ x) ∧ d ∣ x := by
        ext x; simp [X_B, and_assoc]
      rw [heq]
      exact card_coprime_filter_dvd hd_pos hB_prime hcop
    rw [hcard_eq]
    have hprod_div : (∏ p ∈ S, g p) / (d : ℝ) = ∏ p ∈ S, (g p / (p : ℝ)) := by
      rw [Finset.prod_div_distrib]; simp [d, Nat.cast_prod]
    have hprod_sqrt : (∏ p ∈ S, g p) / Real.sqrt (d : ℝ) = ∏ p ∈ S, (g p / Real.sqrt (p : ℝ)) := by
      rw [Finset.prod_div_distrib]
      congr 1
      have hsq : Real.sqrt (d : ℝ) = ∏ p ∈ S, Real.sqrt (p : ℝ) := by
        simp only [d, Nat.cast_prod]
        clear hprod_div hcard_eq hcop hd_pos hgS_nonneg hS_prime hSP hS
        induction S using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.sqrt_mul (by positivity), ih]
      exact hsq
    have hB_nonneg : 0 ≤ ∏ p ∈ B, (1 - 1 / (p : ℝ)) := prod_one_sub_inv_nonneg hB_prime
    by_cases hnd : n / d = 0
    · rw [hnd, coprimeCount_zero, Nat.cast_zero, mul_zero]
      have h1 : 0 ≤ ∏ p ∈ S, (g p / (p : ℝ)) :=
        Finset.prod_nonneg fun p hp => div_nonneg (hg_nonneg p (hS_prime p hp)) (by positivity)
      have h2 : 0 ≤ ∏ p ∈ S, (g p / Real.sqrt (p : ℝ)) :=
        Finset.prod_nonneg fun p hp => div_nonneg (hg_nonneg p (hS_prime p hp)) (by positivity)
      positivity
    · have hnd_pos : 1 ≤ n / d := Nat.pos_of_ne_zero hnd
      have hdn : d ≤ n := by
        have := Nat.div_pos_iff.mp hnd_pos; exact this.2
      have hleg := coprimeCount_nat_legendre_le hB_prime hB_ne (n / d)
      have h1 : (coprimeCount (n / d) B : ℝ) ≤
          ((n / d : ℕ) : ℝ) * (∏ p ∈ B, (1 - 1 / (p : ℝ))) + (2 : ℝ) ^ B.card := by
        have := (abs_le.mp hleg).2; linarith
      have hfloor : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) :=
        Nat.cast_div_le
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt ((n : ℝ) / (d : ℝ)) := by
        rw [Real.one_le_sqrt, one_le_div (by exact_mod_cast hd_pos)]
        exact_mod_cast hdn
      have hsqrt_div : Real.sqrt ((n : ℝ) / (d : ℝ)) = Real.sqrt (n : ℝ) / Real.sqrt (d : ℝ) :=
        Real.sqrt_div (Nat.cast_nonneg n) (d : ℝ)
      have h2 : (coprimeCount (n / d) B : ℝ) ≤
          (∏ p ∈ B, (1 - 1 / (p : ℝ))) * ((n : ℝ) / (d : ℝ)) +
          (2 : ℝ) ^ B.card * (Real.sqrt (n : ℝ) / Real.sqrt (d : ℝ)) := by
        rw [← hsqrt_div]
        have ha : ((n / d : ℕ) : ℝ) * (∏ p ∈ B, (1 - 1 / (p : ℝ))) ≤
            (∏ p ∈ B, (1 - 1 / (p : ℝ))) * ((n : ℝ) / (d : ℝ)) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hfloor hB_nonneg
        have hb : (2 : ℝ) ^ B.card ≤ (2 : ℝ) ^ B.card * Real.sqrt ((n : ℝ) / (d : ℝ)) := by
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) B.card]
        linarith
      calc (∏ p ∈ S, g p) * (coprimeCount (n / d) B : ℝ)
          ≤ (∏ p ∈ S, g p) * ((∏ p ∈ B, (1 - 1 / (p : ℝ))) * ((n : ℝ) / (d : ℝ)) +
              (2 : ℝ) ^ B.card * (Real.sqrt (n : ℝ) / Real.sqrt (d : ℝ))) :=
            mul_le_mul_of_nonneg_left h2 hgS_nonneg
        _ = (∏ p ∈ B, (1 - 1 / (p : ℝ))) * (n : ℝ) * ((∏ p ∈ S, g p) / (d : ℝ)) +
            (2 : ℝ) ^ B.card * Real.sqrt (n : ℝ) * ((∏ p ∈ S, g p) / Real.sqrt (d : ℝ)) := by ring
        _ = _ := by rw [hprod_div, hprod_sqrt]
  -- Step 4: Sum over S ∈ P_n.powerset and factor back via prod_one_add
  have hsum_factored : ∑ x ∈ X_B, (rho x)⁻¹ ^ k ≤
      (∏ p ∈ B, (1 - 1 / (p : ℝ))) * (n : ℝ) * (∏ p ∈ P_n, (1 + g p / (p : ℝ))) +
      (2 : ℝ) ^ B.card * Real.sqrt (n : ℝ) * (∏ p ∈ P_n, (1 + g p / Real.sqrt (p : ℝ))) := by
    calc ∑ x ∈ X_B, (rho x)⁻¹ ^ k
        ≤ ∑ S ∈ P_n.powerset, ((∏ p ∈ B, (1 - 1 / (p : ℝ))) * (n : ℝ) * (∏ p ∈ S, (g p / (p : ℝ))) +
            (2 : ℝ) ^ B.card * Real.sqrt (n : ℝ) * (∏ p ∈ S, (g p / Real.sqrt (p : ℝ)))) :=
          hsum_expand.trans (Finset.sum_le_sum hdiv_bound)
      _ = (∏ p ∈ B, (1 - 1 / (p : ℝ))) * (n : ℝ) * (∑ S ∈ P_n.powerset, ∏ p ∈ S, (g p / (p : ℝ))) +
          (2 : ℝ) ^ B.card * Real.sqrt (n : ℝ) *
            (∑ S ∈ P_n.powerset, ∏ p ∈ S, (g p / Real.sqrt (p : ℝ))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = _ := by rw [← Finset.prod_one_add, ← Finset.prod_one_add]
  -- Step 5: Split P_n into p < M and M ≤ p, bound tails uniformly
  let P_n_sm := P_n.filter (· < M)
  let P_n_bg := P_n.filter (fun p => ¬ p < M)
  have hPn_split : ∀ f : ℕ → ℝ, ∏ p ∈ P_n, f p = (∏ p ∈ P_n_sm, f p) * (∏ p ∈ P_n_bg, f p) := by
    intro f
    rw [← Finset.prod_union (Finset.disjoint_filter_filter_not _ _ _),
      Finset.filter_union_filter_not_eq]
  have hsm_sub : P_n_sm ⊆ P_small := by
    intro p hp
    simp only [P_n_sm, P_n, P_small, Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨hp.2, hp.1.2⟩
  have hbg_sub : P_n_bg ⊆ Finset.Icc M n := by
    intro p hp
    simp only [P_n_bg, P_n, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    exact ⟨Nat.le_of_not_lt hp.2, hp.1.1.2⟩
  have hg_tail : ∀ p ∈ P_n_bg, g p ≤ C / ((p : ℝ) - 1) := by
    intro p hp
    have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
    have hge : M ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
    have hinv : (1 - 1 / (p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      have : (p : ℝ) ≠ 0 := by linarith
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    dsimp [g]; rw [hinv]
    exact pow_one_add_inv_pred_sub_one_le hM hC_tail hge
  -- Bound main Euler product
  have hmain_prod : ∏ p ∈ P_n, (1 + g p / (p : ℝ)) ≤
      (∏ p ∈ P_small, (1 + g p / (p : ℝ))) * (1 - C / ((M : ℝ) - 1))⁻¹ := by
    rw [hPn_split]
    have hsm_le : ∏ p ∈ P_n_sm, (1 + g p / (p : ℝ)) ≤ ∏ p ∈ P_small, (1 + g p / (p : ℝ)) := by
      rw [← Finset.prod_sdiff hsm_sub]
      have hge1 : 1 ≤ ∏ p ∈ P_small \ P_n_sm, (1 + g p / (p : ℝ)) := by
        apply real_one_le_prod
        intro p hp
        have hpr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1
        have := hg_nonneg p hpr
        have : 0 ≤ g p / (p : ℝ) := by positivity
        linarith
      have hpos : 0 ≤ ∏ p ∈ P_n_sm, (1 + g p / (p : ℝ)) := by
        apply Finset.prod_nonneg
        intro p hp
        have hpr := (Finset.mem_filter.mp (hsm_sub hp)).2.1
        have := hg_nonneg p hpr
        have : 0 ≤ g p / (p : ℝ) := by positivity
        linarith
      nlinarith
    have hbg_le : ∏ p ∈ P_n_bg, (1 + g p / (p : ℝ)) ≤ (1 - C / ((M : ℝ) - 1))⁻¹ := by
      have h1 : ∏ p ∈ P_n_bg, (1 + g p / (p : ℝ)) ≤
          ∏ p ∈ P_n_bg, Real.exp (C / (((p : ℝ) - 1) * (p : ℝ))) := by
        apply real_prod_le_prod
        · intro p hp
          have hpr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
          have := hg_nonneg p hpr
          have : 0 ≤ g p / (p : ℝ) := by positivity
          linarith
        · intro p hp
          have hle := hg_tail p hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1.pos
          have h2 : g p / (p : ℝ) ≤ C / (((p : ℝ) - 1) * (p : ℝ)) := by
            calc g p / (p : ℝ) ≤ (C / ((p : ℝ) - 1)) / (p : ℝ) :=
                  div_le_div_of_nonneg_right hle hp_pos.le
              _ = C / (((p : ℝ) - 1) * (p : ℝ)) := div_div _ _ _
          calc 1 + g p / (p : ℝ) ≤ 1 + C / (((p : ℝ) - 1) * (p : ℝ)) := by linarith
            _ ≤ Real.exp (C / (((p : ℝ) - 1) * (p : ℝ))) := by
                have := Real.add_one_le_exp (C / (((p : ℝ) - 1) * (p : ℝ))); linarith
      rw [← Real.exp_sum] at h1
      have hsum_le : ∑ p ∈ P_n_bg, C / (((p : ℝ) - 1) * (p : ℝ)) ≤ C / ((M : ℝ) - 1) := by
        calc ∑ p ∈ P_n_bg, C / (((p : ℝ) - 1) * (p : ℝ))
            ≤ ∑ m ∈ Finset.Icc M n, C / (((m : ℝ) - 1) * (m : ℝ)) := by
              apply Finset.sum_le_sum_of_subset_of_nonneg hbg_sub
              intro m hm _
              have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM.trans (Finset.mem_Icc.mp hm).1
              have : (0 : ℝ) < (m : ℝ) - 1 := by linarith
              positivity
          _ = C * ∑ m ∈ Finset.Icc M n, (1 : ℝ) / (((m : ℝ) - 1) * (m : ℝ)) := by
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
          _ ≤ C * (1 / ((M : ℝ) - 1)) := by
              apply mul_le_mul_of_nonneg_left _ hC0
              by_cases hMn : M ≤ n
              · have htele := sum_inv_mul_succ (a := M - 1) (b := n - 1) (by omega) (by omega)
                have hbij : ∑ m ∈ Finset.Icc M n, (1 : ℝ) / (((m : ℝ) - 1) * (m : ℝ)) =
                    ∑ j ∈ Finset.Icc (M - 1) (n - 1), (1 : ℝ) / ((j : ℝ) * ((j : ℝ) + 1)) := by
                  refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
                  · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
                  · intro m₁ hm₁ m₂ hm₂ h; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
                  · intro j hj; simp only [Finset.mem_Icc] at hj
                    refine ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                  · intro m hm
                    have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
                    have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1]; simp
                    rw [hsub]; ring_nf
                rw [hbij, htele]
                have hMsub : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ M)]; simp
                rw [hMsub]
                have : 0 ≤ (1 : ℝ) / (((n - 1 : ℕ) : ℝ) + 1) := by positivity
                linarith
              · rw [Finset.Icc_eq_empty hMn, Finset.sum_empty]
                have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
                have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by linarith
                positivity
          _ = C / ((M : ℝ) - 1) := by ring
      have hxlt : C / ((M : ℝ) - 1) < 1 := by
        have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by linarith
        exact (div_lt_one hM1).mpr hC_lt
      exact (h1.trans (Real.exp_le_exp.mpr hsum_le)).trans (exp_le_inv_one_sub hxlt)
    have hsm_pos : 0 ≤ ∏ p ∈ P_small, (1 + g p / (p : ℝ)) := by
      apply Finset.prod_nonneg
      intro p hp
      have hpr := (Finset.mem_filter.mp hp).2.1
      have := hg_nonneg p hpr
      have : 0 ≤ g p / (p : ℝ) := by positivity
      linarith
    have hbg_pos : 0 ≤ ∏ p ∈ P_n_bg, (1 + g p / (p : ℝ)) := by
      apply Finset.prod_nonneg
      intro p hp
      have hpr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
      have := hg_nonneg p hpr
      have : 0 ≤ g p / (p : ℝ) := by positivity
      linarith
    exact mul_le_mul hsm_le hbg_le hbg_pos hsm_pos
  -- Bound error Euler product
  have herr_prod : ∏ p ∈ P_n, (1 + g p / Real.sqrt (p : ℝ)) ≤
      (∏ p ∈ P_small, (1 + g p / Real.sqrt (p : ℝ))) *
        Real.exp (3 * C / Real.sqrt ((M : ℝ) - 1)) := by
    rw [hPn_split]
    have hsm_le : ∏ p ∈ P_n_sm, (1 + g p / Real.sqrt (p : ℝ)) ≤
        ∏ p ∈ P_small, (1 + g p / Real.sqrt (p : ℝ)) := by
      rw [← Finset.prod_sdiff hsm_sub]
      have hge1 : 1 ≤ ∏ p ∈ P_small \ P_n_sm, (1 + g p / Real.sqrt (p : ℝ)) := by
        apply real_one_le_prod
        intro p hp
        have hpr := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.1
        have := hg_nonneg p hpr
        have : 0 ≤ g p / Real.sqrt (p : ℝ) := by positivity
        linarith
      have hpos : 0 ≤ ∏ p ∈ P_n_sm, (1 + g p / Real.sqrt (p : ℝ)) := by
        apply Finset.prod_nonneg
        intro p hp
        have hpr := (Finset.mem_filter.mp (hsm_sub hp)).2.1
        have := hg_nonneg p hpr
        have : 0 ≤ g p / Real.sqrt (p : ℝ) := by positivity
        linarith
      nlinarith
    have hbg_le : ∏ p ∈ P_n_bg, (1 + g p / Real.sqrt (p : ℝ)) ≤
        Real.exp (3 * C / Real.sqrt ((M : ℝ) - 1)) := by
      have h1 : ∏ p ∈ P_n_bg, (1 + g p / Real.sqrt (p : ℝ)) ≤
          ∏ p ∈ P_n_bg, Real.exp (C / (((p : ℝ) - 1) * Real.sqrt (p : ℝ))) := by
        apply real_prod_le_prod
        · intro p hp
          have hpr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
          have := hg_nonneg p hpr
          have : 0 ≤ g p / Real.sqrt (p : ℝ) := by positivity
          linarith
        · intro p hp
          have hle := hg_tail p hp
          have h2 : g p / Real.sqrt (p : ℝ) ≤ C / (((p : ℝ) - 1) * Real.sqrt (p : ℝ)) := by
            calc g p / Real.sqrt (p : ℝ) ≤ (C / ((p : ℝ) - 1)) / Real.sqrt (p : ℝ) :=
                  div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)
              _ = C / (((p : ℝ) - 1) * Real.sqrt (p : ℝ)) := div_div _ _ _
          calc 1 + g p / Real.sqrt (p : ℝ)
              ≤ 1 + C / (((p : ℝ) - 1) * Real.sqrt (p : ℝ)) := by linarith
            _ ≤ Real.exp (C / (((p : ℝ) - 1) * Real.sqrt (p : ℝ))) := by
                have := Real.add_one_le_exp (C / (((p : ℝ) - 1) * Real.sqrt (p : ℝ))); linarith
      rw [← Real.exp_sum] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      calc ∑ p ∈ P_n_bg, C / (((p : ℝ) - 1) * Real.sqrt (p : ℝ))
          ≤ ∑ m ∈ Finset.Icc M n, C / (((m : ℝ) - 1) * Real.sqrt (m : ℝ)) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg hbg_sub
            intro m hm _
            have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hM.trans (Finset.mem_Icc.mp hm).1
            have : (0 : ℝ) < (m : ℝ) - 1 := by linarith
            positivity
        _ = C * ∑ m ∈ Finset.Icc M n, (1 : ℝ) / (((m : ℝ) - 1) * Real.sqrt (m : ℝ)) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; ring
        _ ≤ C * (3 / Real.sqrt ((M : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left (sum_inv_pred_mul_sqrt_le hM) hC0
        _ = 3 * C / Real.sqrt ((M : ℝ) - 1) := by ring
    have hsm_pos : 0 ≤ ∏ p ∈ P_small, (1 + g p / Real.sqrt (p : ℝ)) := by
      apply Finset.prod_nonneg
      intro p hp
      have hpr := (Finset.mem_filter.mp hp).2.1
      have := hg_nonneg p hpr
      have : 0 ≤ g p / Real.sqrt (p : ℝ) := by positivity
      linarith
    have hbg_pos : 0 ≤ ∏ p ∈ P_n_bg, (1 + g p / Real.sqrt (p : ℝ)) := by
      apply Finset.prod_nonneg
      intro p hp
      have hpr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.1
      have := hg_nonneg p hpr
      have : 0 ≤ g p / Real.sqrt (p : ℝ) := by positivity
      linarith
    exact mul_le_mul hsm_le hbg_le hbg_pos hsm_pos
  -- Step 6: Combine!
  refine hmarkov.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hB_nonneg : 0 ≤ ∏ p ∈ B, (1 - 1 / (p : ℝ)) := prod_one_sub_inv_nonneg hB_prime
  have hterm1 : (∏ p ∈ B, (1 - 1 / (p : ℝ))) * (n : ℝ) * (∏ p ∈ P_n, (1 + g p / (p : ℝ))) ≤
      (∏ p ∈ B, (1 - 1 / (p : ℝ))) * (∏ p ∈ P_small, (1 + g p / (p : ℝ))) *
        (1 - C / ((M : ℝ) - 1))⁻¹ * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hmain_prod (mul_nonneg hB_nonneg (Nat.cast_nonneg n))
    linarith
  have hterm2 : (2 : ℝ) ^ B.card * Real.sqrt (n : ℝ) *
        (∏ p ∈ P_n, (1 + g p / Real.sqrt (p : ℝ))) ≤ E_err * Real.sqrt (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left herr_prod (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ B.card * Real.sqrt (n : ℝ))
    dsimp [E_err]; linarith
  exact hsum_factored.trans (add_le_add hterm1 hterm2)

/-! ## 5. Concrete Numeric Instantiations (`decide`-Verified Pure Kernel!) -/

private lemma check_prod_ge5_k8 : prodUbList 8 10000 (primesInIcoList 5 100) ≤ 36509 := by decide
private lemma check_prod_ge7_k12 : prodUbList 12 10000 (primesInIcoList 7 100) ≤ 29889 := by decide
private lemma check_prod_ge3_k8 : prodUbList 8 10000 (primesInIcoList 3 100) ≤ 336140 := by decide
private lemma check_sum_5_100 : sumInvSqUbList 1000000 (primesInIcoList 5 100) ≤ 89330 := by decide
private lemma check_sum_17_150 : sumInvSqUbList 1000000 (primesInIcoList 17 150) ≤ 15458 := by decide
private lemma check_sum_150_300 : sumInvSqUbList 1000000 (primesInIcoList 150 300) ≤ 629 := by decide

private lemma sum_inv_sq_17_300_le :
    ∑ p ∈ (Finset.Ico 17 300).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 16087 / 1000000 := by
  have hpart : (Finset.Ico 17 300).filter Nat.Prime =
      (Finset.Ico 17 150).filter Nat.Prime ∪ (Finset.Ico 150 300).filter Nat.Prime := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, hpr⟩
      by_cases h : p < 150
      · left; exact ⟨⟨h1, h⟩, hpr⟩
      · right; exact ⟨⟨by omega, h2⟩, hpr⟩
    · rintro (⟨⟨h1, h2⟩, hpr⟩ | ⟨⟨h1, h2⟩, hpr⟩) <;> exact ⟨⟨by omega, by omega⟩, hpr⟩
  have hdisj : Disjoint ((Finset.Ico 17 150).filter Nat.Prime) ((Finset.Ico 150 300).filter Nat.Prime) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_Ico] at h1 h2; omega
  rw [hpart, Finset.sum_union hdisj]
  have h1 := sum_inv_sq_primesIco_le (by norm_num : 0 < 1000000) check_sum_17_150
  have h2 := sum_inv_sq_primesIco_le (by norm_num : 0 < 1000000) check_sum_150_300
  linarith

private lemma tail_k8_M100 :
    ∑ i ∈ Finset.range 8, (1 + 1 / ((100 : ℝ) - 1)) ^ i ≤ (9 : ℝ) := by
  norm_num [Finset.sum_range_succ]

private lemma tail_k12_M100 :
    ∑ i ∈ Finset.range 12, (1 + 1 / ((100 : ℝ) - 1)) ^ i ≤ (13 : ℝ) := by
  norm_num [Finset.sum_range_succ]

/-- `C_6(n)` (`gcd(x, 6) = 1`) bound for `rho x ≤ t`: `≤ (41/30) * t^8 * n + E * √n`. -/
lemma rankin_C6_k8 :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ n : ℕ, ∀ t : ℝ, 0 < t →
      ((((Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ rho x ≤ t).card : ℝ) ≤
        (41 / 30 : ℝ) * t ^ 8 * (n : ℝ) + E * Real.sqrt (n : ℝ)) := by
  classical
  have hB_pr : ∀ p ∈ ({2, 3} : Finset ℕ), Nat.Prime p := by
    intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num
  have hB_lt : ∀ p ∈ ({2, 3} : Finset ℕ), p < 100 := by
    intro p hp; simp at hp; omega
  obtain ⟨E0, hE0, hbound⟩ := rankin_moment_bound hB_pr (by simp) (k := 8) (M := 100)
    (by omega) (by omega) hB_lt (C := 9) (by norm_num) (by norm_num) tail_k8_M100
  refine ⟨E0, hE0, fun n t ht => ?_⟩
  by_cases ht1 : t ≤ 1
  · have hb := hbound n t ht
    have hfilt : ((Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ rho x ≤ t).card =
        ((Finset.Icc 1 n).filter fun x => (∀ p ∈ ({2, 3} : Finset ℕ), ¬ p ∣ x) ∧ rho x ≤ t).card := by
      congr 1; ext x; simp
    rw [hfilt]
    have hprod_B : ∏ p ∈ ({2, 3} : Finset ℕ), (1 - 1 / (p : ℝ)) = 1 / 3 := by
      rw [Finset.prod_pair (by norm_num)]; norm_num
    have hset_eq : ((Finset.range 100).filter fun p => p.Prime ∧ p ∉ ({2, 3} : Finset ℕ)) =
        (Finset.Ico 5 100).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      constructor
      · rintro ⟨hlt, hpr, h2, h3⟩
        have := hpr.two_le
        refine ⟨⟨?_, hlt⟩, hpr⟩
        by_contra hlt5
        interval_cases p <;> (try norm_num at hpr) <;> (try contradiction)
      · rintro ⟨⟨hge5, hlt⟩, hpr⟩
        exact ⟨hlt, hpr, by omega, by omega⟩
    rw [hprod_B, hset_eq] at hb
    have hpub := prod_primesIco_le_of_prodUb (by norm_num : 0 < 10000) check_prod_ge5_k8
    have hinv : (1 - (9 : ℝ) / (((100 : ℕ) : ℝ) - 1))⁻¹ = 11 / 10 := by norm_num
    rw [hinv] at hb
    have ht8_le1 : t ^ 8 ≤ 1 := pow_le_one₀ ht.le ht1
    have hcoeff : (1 / 3 : ℝ) * (∏ p ∈ (Finset.Ico 5 100).filter Nat.Prime,
        (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ 8 - 1) / (p : ℝ))) * (11 / 10 : ℝ) ≤ 41 / 30 := by
      have : (36509 : ℝ) / 10000 * (11 / 10) ≤ 41 / 10 := by norm_num
      linarith
    have hmain_le : t ^ 8 * ((1 / 3 : ℝ) *
        (∏ p ∈ (Finset.Ico 5 100).filter Nat.Prime,
          (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ 8 - 1) / (p : ℝ))) * (11 / 10 : ℝ) * (n : ℝ)) ≤
        (41 / 30 : ℝ) * t ^ 8 * (n : ℝ) := by
      have : 0 ≤ t ^ 8 * (n : ℝ) := by positivity
      nlinarith
    have herr_le : t ^ 8 * (E0 * Real.sqrt (n : ℝ)) ≤ E0 * Real.sqrt (n : ℝ) := by
      nlinarith [mul_nonneg hE0 (Real.sqrt_nonneg (n : ℝ))]
    rw [mul_add] at hb
    have hcard_eq :
        (((Finset.Icc 1 n).filter fun x => (∀ p ∈ ({2, 3} : Finset ℕ), ¬ p ∣ x) ∧ rho x ≤ t).card : ℝ) ≤
        t ^ 8 * ((1 / 3 : ℝ) *
          (∏ p ∈ (Finset.Ico 5 100).filter Nat.Prime,
            (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ 8 - 1) / (p : ℝ))) * (11 / 10 : ℝ) * (n : ℝ)) +
        t ^ 8 * (E0 * Real.sqrt (n : ℝ)) := by
      refine le_trans (le_of_eq ?_) hb
      congr 2
    linarith
  · push Not at ht1
    have hcard : (((Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ rho x ≤ t).card : ℝ) ≤ (n : ℝ) := by
      have hle : ((Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ rho x ≤ t).card ≤ n := by
        calc _ ≤ (Finset.Icc 1 n).card := Finset.card_filter_le _ _
          _ = n := by simp
      exact_mod_cast hle
    have ht8 : (1 : ℝ) ≤ t ^ 8 := one_le_pow₀ ht1.le
    have : 0 ≤ E0 * Real.sqrt (n : ℝ) := mul_nonneg hE0 (Real.sqrt_nonneg _)
    nlinarith

/-- `C_{30}(n)` (`gcd(x, 30) = 1`) bound at `t = 3/4`: `≤ (3/100) * n + E * √n`. -/
lemma rankin_C30_k12 :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ n : ℕ,
      ((((Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x ∧ ¬ 5 ∣ x) ∧ rho x ≤ (3 / 4 : ℝ)).card : ℝ) ≤
        (3 / 100 : ℝ) * (n : ℝ) + E * Real.sqrt (n : ℝ)) := by
  classical
  have hB_pr : ∀ p ∈ ({2, 3, 5} : Finset ℕ), Nat.Prime p := by
    intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> norm_num
  have hB_lt : ∀ p ∈ ({2, 3, 5} : Finset ℕ), p < 100 := by
    intro p hp; simp at hp; omega
  obtain ⟨E0, hE0, hbound⟩ := rankin_moment_bound hB_pr (by simp) (k := 12) (M := 100)
    (by omega) (by omega) hB_lt (C := 13) (by norm_num) (by norm_num) tail_k12_M100
  refine ⟨E0, hE0, fun n => ?_⟩
  have hfilt : ((Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x ∧ ¬ 5 ∣ x) ∧ rho x ≤ (3 / 4 : ℝ)) =
      ((Finset.Icc 1 n).filter fun x => (∀ p ∈ ({2, 3, 5} : Finset ℕ), ¬ p ∣ x) ∧ rho x ≤ (3 / 4 : ℝ)) := by
    ext x; simp [and_assoc]
  rw [hfilt]
  have hb := hbound n (3 / 4 : ℝ) (by norm_num)
  have hprod_B : ∏ p ∈ ({2, 3, 5} : Finset ℕ), (1 - 1 / (p : ℝ)) = 4 / 15 := by
    rw [Finset.prod_insert (by simp), Finset.prod_pair (by norm_num)]; norm_num
  have hset_eq : ((Finset.range 100).filter fun p => p.Prime ∧ p ∉ ({2, 3, 5} : Finset ℕ)) =
      (Finset.Ico 7 100).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Finset.mem_insert,
      Finset.mem_singleton, not_or]
    constructor
    · rintro ⟨hlt, hpr, h2, h3, h5⟩
      have := hpr.two_le
      refine ⟨⟨?_, hlt⟩, hpr⟩
      by_contra hlt7
      interval_cases p <;> (try norm_num at hpr) <;> (try contradiction)
    · rintro ⟨⟨hge7, hlt⟩, hpr⟩
      exact ⟨hlt, hpr, by omega, by omega, by omega⟩
  rw [hprod_B, hset_eq] at hb
  have hpub := prod_primesIco_le_of_prodUb (by norm_num : 0 < 10000) check_prod_ge7_k12
  have hinv : (1 - (13 : ℝ) / (((100 : ℕ) : ℝ) - 1))⁻¹ = 99 / 86 := by norm_num
  rw [hinv] at hb
  have hcoeff : (3 / 4 : ℝ) ^ 12 * ((4 / 15 : ℝ) *
      (∏ p ∈ (Finset.Ico 7 100).filter Nat.Prime,
        (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ 12 - 1) / (p : ℝ))) * (99 / 86 : ℝ)) ≤ 3 / 100 := by
    have : (3 / 4 : ℝ) ^ 12 * ((4 / 15 : ℝ) * ((29889 : ℝ) / 10000) * (99 / 86 : ℝ)) ≤ 3 / 100 := by
      norm_num
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) 12]
  have herr_le : (3 / 4 : ℝ) ^ 12 * (E0 * Real.sqrt (n : ℝ)) ≤ E0 * Real.sqrt (n : ℝ) := by
    have : (3 / 4 : ℝ) ^ 12 ≤ 1 := by norm_num
    nlinarith [mul_nonneg hE0 (Real.sqrt_nonneg (n : ℝ))]
  rw [mul_add] at hb
  have hmain_le : (3 / 4 : ℝ) ^ 12 * ((4 / 15 : ℝ) *
      (∏ p ∈ (Finset.Ico 7 100).filter Nat.Prime,
        (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ 12 - 1) / (p : ℝ))) * (99 / 86 : ℝ) * (n : ℝ)) ≤
      (3 / 100 : ℝ) * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg n)
    linarith
  have hb' : (((Finset.Icc 1 n).filter fun x => (∀ p ∈ ({2, 3, 5} : Finset ℕ), ¬ p ∣ x) ∧ rho x ≤ (3 / 4 : ℝ)).card : ℝ) ≤
      (3 / 4 : ℝ) ^ 12 * ((4 / 15 : ℝ) *
        (∏ p ∈ (Finset.Ico 7 100).filter Nat.Prime,
          (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ 12 - 1) / (p : ℝ))) * (99 / 86 : ℝ) * (n : ℝ)) +
      (3 / 4 : ℝ) ^ 12 * (E0 * Real.sqrt (n : ℝ)) := by
    refine le_trans (le_of_eq ?_) hb
    congr 2
  linarith

/-- Odd integers with `rho x ≤ 9/20`: `≤ (32/1000) * n + E * √n`. -/
lemma rankin_odd_k8 :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ n : ℕ,
      ((((Finset.Icc 1 n).filter fun x => Odd x ∧ rho x ≤ (9 / 20 : ℝ)).card : ℝ) ≤
        (32 / 1000 : ℝ) * (n : ℝ) + E * Real.sqrt (n : ℝ)) := by
  classical
  have hB_pr : ∀ p ∈ ({2} : Finset ℕ), Nat.Prime p := by
    intro p hp; simp at hp; subst hp; norm_num
  have hB_lt : ∀ p ∈ ({2} : Finset ℕ), p < 100 := by
    intro p hp; simp at hp; omega
  obtain ⟨E0, hE0, hbound⟩ := rankin_moment_bound hB_pr (by simp) (k := 8) (M := 100)
    (by omega) (by omega) hB_lt (C := 9) (by norm_num) (by norm_num) tail_k8_M100
  refine ⟨E0, hE0, fun n => ?_⟩
  have hfilt : ((Finset.Icc 1 n).filter fun x => Odd x ∧ rho x ≤ (9 / 20 : ℝ)) =
      ((Finset.Icc 1 n).filter fun x => (∀ p ∈ ({2} : Finset ℕ), ¬ p ∣ x) ∧ rho x ≤ (9 / 20 : ℝ)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_singleton, forall_eq, Nat.odd_iff]
    constructor <;> rintro ⟨hx, h1, h2⟩ <;> refine ⟨hx, ?_, h2⟩ <;> omega
  rw [hfilt]
  have hb := hbound n (9 / 20 : ℝ) (by norm_num)
  have hprod_B : ∏ p ∈ ({2} : Finset ℕ), (1 - 1 / (p : ℝ)) = 1 / 2 := by
    simp; norm_num
  have hset_eq : ((Finset.range 100).filter fun p => p.Prime ∧ p ∉ ({2} : Finset ℕ)) =
      (Finset.Ico 3 100).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨hlt, hpr, h2⟩
      have := hpr.two_le
      exact ⟨⟨by omega, hlt⟩, hpr⟩
    · rintro ⟨⟨hge3, hlt⟩, hpr⟩
      exact ⟨hlt, hpr, by omega⟩
  rw [hprod_B, hset_eq] at hb
  have hpub := prod_primesIco_le_of_prodUb (by norm_num : 0 < 10000) check_prod_ge3_k8
  have hinv : (1 - (9 : ℝ) / (((100 : ℕ) : ℝ) - 1))⁻¹ = 11 / 10 := by norm_num
  rw [hinv] at hb
  have hcoeff : (9 / 20 : ℝ) ^ 8 * ((1 / 2 : ℝ) *
      (∏ p ∈ (Finset.Ico 3 100).filter Nat.Prime,
        (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ 8 - 1) / (p : ℝ))) * (11 / 10 : ℝ)) ≤ 32 / 1000 := by
    have : (9 / 20 : ℝ) ^ 8 * ((1 / 2 : ℝ) * ((336140 : ℝ) / 10000) * (11 / 10 : ℝ)) ≤ 32 / 1000 := by
      norm_num
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 20) 8]
  have herr_le : (9 / 20 : ℝ) ^ 8 * (E0 * Real.sqrt (n : ℝ)) ≤ E0 * Real.sqrt (n : ℝ) := by
    have : (9 / 20 : ℝ) ^ 8 ≤ 1 := by norm_num
    nlinarith [mul_nonneg hE0 (Real.sqrt_nonneg (n : ℝ))]
  rw [mul_add] at hb
  have hmain_le : (9 / 20 : ℝ) ^ 8 * ((1 / 2 : ℝ) *
      (∏ p ∈ (Finset.Ico 3 100).filter Nat.Prime,
        (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ 8 - 1) / (p : ℝ))) * (11 / 10 : ℝ) * (n : ℝ)) ≤
      (32 / 1000 : ℝ) * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg n)
    linarith
  have hb' : (((Finset.Icc 1 n).filter fun x => (∀ p ∈ ({2} : Finset ℕ), ¬ p ∣ x) ∧ rho x ≤ (9 / 20 : ℝ)).card : ℝ) ≤
      (9 / 20 : ℝ) ^ 8 * ((1 / 2 : ℝ) *
        (∏ p ∈ (Finset.Ico 3 100).filter Nat.Prime,
          (1 + ((1 - 1 / (p : ℝ))⁻¹ ^ 8 - 1) / (p : ℝ))) * (11 / 10 : ℝ) * (n : ℝ)) +
      (9 / 20 : ℝ) ^ 8 * (E0 * Real.sqrt (n : ℝ)) := by
    refine le_trans (le_of_eq ?_) hb
    congr 2
  linarith

/-- Divisible-by-5 piece of `C_6(n)` with `rho x ≤ 3/4`: `≤ (5/100) * n + 20000`. -/
lemma subcase_1b_div5 (n : ℕ) :
    ((((Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x ∧ 5 ∣ x) ∧ rho x ≤ (3 / 4 : ℝ)).card : ℝ) ≤
      (5 / 100 : ℝ) * (n : ℝ) + 20000) := by
  classical
  let S_all := (Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x ∧ 5 ∣ x) ∧ rho x ≤ (3 / 4 : ℝ)
  let S7 := (Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ 35 ∣ x
  let S11 := (Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ 55 ∣ x
  let S13 := (Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ 65 ∣ x
  let S_rem := (Finset.Icc 1 n).filter fun x =>
    (¬ 2 ∣ x ∧ ¬ 3 ∣ x ∧ 5 ∣ x ∧ ¬ 7 ∣ x ∧ ¬ 11 ∣ x ∧ ¬ 13 ∣ x) ∧ rho x ≤ (3 / 4 : ℝ)
  have hsub : S_all ⊆ S7 ∪ S11 ∪ S13 ∪ S_rem := by
    intro x hx
    simp only [S_all, S7, S11, S13, S_rem, Finset.mem_union, Finset.mem_filter] at hx ⊢
    obtain ⟨hxI, ⟨h2, h3, h5⟩, hrho⟩ := hx
    by_cases h7 : 7 ∣ x
    · left; left; left; exact ⟨hxI, ⟨h2, h3⟩, Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h5 h7⟩
    · by_cases h11 : 11 ∣ x
      · left; left; right; exact ⟨hxI, ⟨h2, h3⟩, Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h5 h11⟩
      · by_cases h13 : 13 ∣ x
        · left; right; exact ⟨hxI, ⟨h2, h3⟩, Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h5 h13⟩
        · right; exact ⟨hxI, ⟨h2, h3, h5, h7, h11, h13⟩, hrho⟩
  have hB23_pr : ∀ p ∈ ({2, 3} : Finset ℕ), Nat.Prime p := by
    intro p hp; simp at hp; rcases hp with rfl | rfl <;> norm_num
  have hB23_prod : ∏ p ∈ ({2, 3} : Finset ℕ), (1 - 1 / (p : ℝ)) = 1 / 3 := by
    rw [Finset.prod_pair (by norm_num)]; norm_num
  have hcount_d : ∀ d : ℕ, 0 < d → ¬ 2 ∣ d → ¬ 3 ∣ d →
      ((((Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ d ∣ x).card : ℝ) ≤
        (n : ℝ) / (3 * (d : ℝ)) + 4) := by
    intro d hd h2d h3d
    have heq : ((Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ d ∣ x).card =
        coprimeCount (n / d) {2, 3} := by
      have hcd := card_coprime_filter_dvd (n := n) hd hB23_pr
        (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption)
      convert hcd using 2
      ext x; simp
    rw [heq]
    have hleg := (abs_le.mp (coprimeCount_nat_legendre_le hB23_pr (by simp) (n / d))).2
    rw [hB23_prod] at hleg
    have hcard23 : (2 : ℝ) ^ ({2, 3} : Finset ℕ).card = 4 := by
      have : ({2, 3} : Finset ℕ).card = 2 := by decide
      rw [this]; norm_num
    rw [hcard23] at hleg
    have hfl : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / (d : ℝ) := Nat.cast_div_le
    have hdiv : ((n : ℝ) / (d : ℝ)) * (1 / 3 : ℝ) = (n : ℝ) / (3 * (d : ℝ)) := by ring
    linarith
  have hS7 : (S7.card : ℝ) ≤ (n : ℝ) / 105 + 4 := by
    have h := hcount_d 35 (by norm_num) (by decide) (by decide)
    have h3 : (3 : ℝ) * ((35 : ℕ) : ℝ) = 105 := by norm_num
    rw [h3] at h; exact h
  have hS11 : (S11.card : ℝ) ≤ (n : ℝ) / 165 + 4 := by
    have h := hcount_d 55 (by norm_num) (by decide) (by decide)
    have h3 : (3 : ℝ) * ((55 : ℕ) : ℝ) = 165 := by norm_num
    rw [h3] at h; exact h
  have hS13 : (S13.card : ℝ) ≤ (n : ℝ) / 195 + 4 := by
    have h := hcount_d 65 (by norm_num) (by decide) (by decide)
    have h3 : (3 : ℝ) * ((65 : ℕ) : ℝ) = 195 := by norm_num
    rw [h3] at h; exact h
  -- Bound S_rem via 1-line Markov on ∑_{p | x, p ≥ 17} 1/p ≥ 1/16
  have hSrem : (S_rem.card : ℝ) ≤ (29 / 1000 : ℝ) * (n : ℝ) + 19200 := by
    have hpt : ∀ x ∈ S_rem, (1 / 16 : ℝ) ≤
        ∑ p ∈ (Finset.Icc 17 n).filter Nat.Prime, if p ∣ x then (1 : ℝ) / (p : ℝ) else 0 := by
      intro x hx
      simp only [S_rem, Finset.mem_filter, Finset.mem_Icc] at hx
      obtain ⟨⟨hx1, hxn⟩, ⟨h2, h3, h5, h7, h11, h13⟩, hrho⟩ := hx
      have hx_pos : 0 < x := by omega
      have h5mem : 5 ∈ x.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hx_pos.ne'⟩
      rw [rho_eq_prod hx_pos, ← Finset.mul_prod_erase _ _ h5mem] at hrho
      have hprod_le : ∏ p ∈ x.primeFactors.erase 5, (1 - 1 / (p : ℝ)) ≤ 15 / 16 := by
        have : (1 - 1 / ((5 : ℕ) : ℝ)) = 4 / 5 := by norm_num
        rw [this] at hrho; linarith
      have hbern := bernoulli_prod_one_sub (x.primeFactors.erase 5) (fun p => 1 / (p : ℝ))
        (fun p _ => by positivity) (fun p hp => by
          have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
          rw [div_le_one (by positivity)]; linarith)
      have hsum_ge : (1 / 16 : ℝ) ≤ ∑ p ∈ x.primeFactors.erase 5, (1 : ℝ) / (p : ℝ) := by linarith
      rw [← Finset.sum_filter]
      refine hsum_ge.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity)
      intro p hp
      have hp_ne5 : p ≠ 5 := (Finset.mem_erase.mp hp).1
      have hp_pf : p ∈ x.primeFactors := Finset.mem_of_mem_erase hp
      have hpr := Nat.prime_of_mem_primeFactors hp_pf
      have hdvd := Nat.dvd_of_mem_primeFactors hp_pf
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨⟨?_, (Nat.le_of_dvd hx_pos hdvd).trans hxn⟩, hpr⟩, hdvd⟩
      by_contra hlt17
      have hp2 := hpr.two_le
      interval_cases p <;> (try exact h2 hdvd) <;> (try exact h3 hdvd) <;> (try exact hp_ne5 rfl) <;>
        (try exact h7 hdvd) <;> (try exact h11 hdvd) <;> (try exact h13 hdvd) <;> (try norm_num at hpr)
    have hsum1 : (1 / 16 : ℝ) * (S_rem.card : ℝ) ≤
        ∑ p ∈ (Finset.Icc 17 n).filter Nat.Prime,
          ((1 : ℝ) / (p : ℝ)) * ((S_rem.filter fun x => p ∣ x).card : ℝ) := by
      calc (1 / 16 : ℝ) * (S_rem.card : ℝ)
          = ∑ _x ∈ S_rem, (1 / 16 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ ∑ x ∈ S_rem, ∑ p ∈ (Finset.Icc 17 n).filter Nat.Prime,
              if p ∣ x then (1 : ℝ) / (p : ℝ) else 0 := Finset.sum_le_sum hpt
        _ = ∑ p ∈ (Finset.Icc 17 n).filter Nat.Prime,
              ∑ x ∈ S_rem, if p ∣ x then (1 : ℝ) / (p : ℝ) else 0 := Finset.sum_comm
        _ = _ := by
            apply Finset.sum_congr rfl; intro p _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    -- Split primes at 300
    let P_lo := ((Finset.Icc 17 n).filter Nat.Prime).filter (· < 300)
    let P_hi := ((Finset.Icc 17 n).filter Nat.Prime).filter (fun p => ¬ p < 300)
    have hsplit : ∑ p ∈ (Finset.Icc 17 n).filter Nat.Prime,
          ((1 : ℝ) / (p : ℝ)) * ((S_rem.filter fun x => p ∣ x).card : ℝ) =
        (∑ p ∈ P_lo, ((1 : ℝ) / (p : ℝ)) * ((S_rem.filter fun x => p ∣ x).card : ℝ)) +
        (∑ p ∈ P_hi, ((1 : ℝ) / (p : ℝ)) * ((S_rem.filter fun x => p ∣ x).card : ℝ)) := by
      rw [← Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _),
        Finset.filter_union_filter_not_eq]
    have hlo : ∑ p ∈ P_lo, ((1 : ℝ) / (p : ℝ)) * ((S_rem.filter fun x => p ∣ x).card : ℝ) ≤
        ((n : ℝ) / 15) * (16087 / 1000000 : ℝ) + 1200 := by
      have hterm : ∀ p ∈ P_lo, ((1 : ℝ) / (p : ℝ)) * ((S_rem.filter fun x => p ∣ x).card : ℝ) ≤
          ((n : ℝ) / 15) * ((1 : ℝ) / ((p : ℝ) ^ 2)) + 4 := by
        intro p hp
        have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hp17 : 17 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).1
        have hsubp : S_rem.filter (fun x => p ∣ x) ⊆
            (Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ (5 * p) ∣ x := by
          intro x hx
          simp only [S_rem, Finset.mem_filter] at hx ⊢
          have hcop5p : Nat.Coprime 5 p :=
            (Nat.coprime_primes (by norm_num) hpr).mpr (by omega)
          exact ⟨hx.1.1, ⟨hx.1.2.1.1, hx.1.2.1.2.1⟩, hcop5p.mul_dvd_of_dvd_of_dvd hx.1.2.1.2.2.1 hx.2⟩
        have hcard_le : ((S_rem.filter fun x => p ∣ x).card : ℝ) ≤ (n : ℝ) / (3 * ((5 * p : ℕ) : ℝ)) + 4 := by
          have hc1 : ((S_rem.filter fun x => p ∣ x).card : ℝ) ≤
              (((Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ (5 * p) ∣ x).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsubp
          have h2nd : ¬ 2 ∣ (5 * p) := by
            intro h; rcases (by norm_num : Nat.Prime 2).dvd_mul.mp h with h1 | h2
            · norm_num at h1
            · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hpr).mp h2; omega
          have h3nd : ¬ 3 ∣ (5 * p) := by
            intro h; rcases (by norm_num : Nat.Prime 3).dvd_mul.mp h with h1 | h2
            · norm_num at h1
            · have := (Nat.prime_dvd_prime_iff_eq (by norm_num) hpr).mp h2; omega
          exact hc1.trans (hcount_d (5 * p) (by omega) h2nd h3nd)
        have hinv_le1 : (1 : ℝ) / (p : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ p)
        calc ((1 : ℝ) / (p : ℝ)) * ((S_rem.filter fun x => p ∣ x).card : ℝ)
            ≤ ((1 : ℝ) / (p : ℝ)) * ((n : ℝ) / (3 * ((5 * p : ℕ) : ℝ)) + 4) :=
              mul_le_mul_of_nonneg_left hcard_le (by positivity)
          _ = ((n : ℝ) / 15) * ((1 : ℝ) / ((p : ℝ) ^ 2)) + 4 * ((1 : ℝ) / (p : ℝ)) := by
              push_cast; field_simp; ring
          _ ≤ ((n : ℝ) / 15) * ((1 : ℝ) / ((p : ℝ) ^ 2)) + 4 := by linarith
      have hP_sub : P_lo ⊆ (Finset.Ico 17 300).filter Nat.Prime := by
        intro p hp
        simp only [P_lo, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hp ⊢
        exact ⟨⟨hp.1.1.1, hp.2⟩, hp.1.2⟩
      have hsum_inv := sum_inv_sq_17_300_le
      have hcard_Plo : (P_lo.card : ℝ) ≤ 300 := by
        have h1 : P_lo.card ≤ (Finset.Ico 17 300).card :=
          Finset.card_le_card (hP_sub.trans (Finset.filter_subset _ _))
        have h2 : (Finset.Ico 17 300).card ≤ 300 := by simp
        exact_mod_cast h1.trans h2
      calc ∑ p ∈ P_lo, ((1 : ℝ) / (p : ℝ)) * ((S_rem.filter fun x => p ∣ x).card : ℝ)
          ≤ ∑ p ∈ P_lo, (((n : ℝ) / 15) * ((1 : ℝ) / ((p : ℝ) ^ 2)) + 4) :=
            Finset.sum_le_sum hterm
        _ = ((n : ℝ) / 15) * (∑ p ∈ P_lo, (1 : ℝ) / ((p : ℝ) ^ 2)) + 4 * (P_lo.card : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ((n : ℝ) / 15) * (∑ p ∈ (Finset.Ico 17 300).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2)) + 1200 := by
            have hs1 : ∑ p ∈ P_lo, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
                ∑ p ∈ (Finset.Ico 17 300).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg hP_sub fun _ _ _ => by positivity
            have hm1 := mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ (n : ℝ) / 15)
            linarith
        _ ≤ ((n : ℝ) / 15) * (16087 / 1000000 : ℝ) + 1200 := by
            have hm2 := mul_le_mul_of_nonneg_left hsum_inv (by positivity : 0 ≤ (n : ℝ) / 15)
            linarith
    have hhi : ∑ p ∈ P_hi, ((1 : ℝ) / (p : ℝ)) * ((S_rem.filter fun x => p ∣ x).card : ℝ) ≤
        ((n : ℝ) / 5) * (1 / 299 : ℝ) := by
      have hterm : ∀ p ∈ P_hi, ((1 : ℝ) / (p : ℝ)) * ((S_rem.filter fun x => p ∣ x).card : ℝ) ≤
          ((n : ℝ) / 5) * ((1 : ℝ) / ((p : ℝ) ^ 2)) := by
        intro p hp
        have hpr : p.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hp300 : 300 ≤ p := Nat.le_of_not_lt (Finset.mem_filter.mp hp).2
        have hcop5p : Nat.Coprime 5 p := (Nat.coprime_primes (by norm_num) hpr).mpr (by omega)
        have hsubp : S_rem.filter (fun x => p ∣ x) ⊆ (Finset.Icc 1 n).filter fun x => (5 * p) ∣ x := by
          intro x hx
          simp only [S_rem, Finset.mem_filter] at hx ⊢
          exact ⟨hx.1.1, hcop5p.mul_dvd_of_dvd_of_dvd hx.1.2.1.2.2.1 hx.2⟩
        have hcard_div : ((Finset.Icc 1 n).filter fun x => (5 * p) ∣ x).card ≤ n / (5 * p) := by
          have hinj : ∀ x ∈ (Finset.Icc 1 n).filter fun x => (5 * p) ∣ x, x / (5 * p) ∈ Finset.Icc 1 (n / (5 * p)) := by
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
            exact ⟨Nat.div_pos (Nat.le_of_dvd hx.1.1 hx.2) (by omega), Nat.div_le_div_right hx.1.2⟩
          have hc := Finset.card_le_card_of_injOn (fun x => x / (5 * p)) hinj (by
            intro x₁ hx₁ x₂ hx₂ heq
            dsimp at heq
            have h1 := (Finset.mem_filter.mp hx₁).2
            have h2 := (Finset.mem_filter.mp hx₂).2
            calc x₁ = (5 * p) * (x₁ / (5 * p)) := (Nat.mul_div_cancel' h1).symm
              _ = (5 * p) * (x₂ / (5 * p)) := by rw [heq]
              _ = x₂ := Nat.mul_div_cancel' h2)
          simpa using hc
        have hcard_r : ((S_rem.filter fun x => p ∣ x).card : ℝ) ≤ (n : ℝ) / ((5 * p : ℕ) : ℝ) := by
          have hc1 : ((S_rem.filter fun x => p ∣ x).card : ℝ) ≤ ((n / (5 * p) : ℕ) : ℝ) := by
            exact_mod_cast (Finset.card_le_card hsubp).trans hcard_div
          exact hc1.trans Nat.cast_div_le
        calc ((1 : ℝ) / (p : ℝ)) * ((S_rem.filter fun x => p ∣ x).card : ℝ)
            ≤ ((1 : ℝ) / (p : ℝ)) * ((n : ℝ) / ((5 * p : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hcard_r (by positivity)
          _ = ((n : ℝ) / 5) * ((1 : ℝ) / ((p : ℝ) ^ 2)) := by
              push_cast; field_simp
      have hPhi_sub : P_hi ⊆ Finset.Icc 300 n := by
        intro p hp
        simp only [P_hi, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
        exact ⟨Nat.le_of_not_lt hp.2, hp.1.1.2⟩
      calc ∑ p ∈ P_hi, ((1 : ℝ) / (p : ℝ)) * ((S_rem.filter fun x => p ∣ x).card : ℝ)
          ≤ ∑ p ∈ P_hi, ((n : ℝ) / 5) * ((1 : ℝ) / ((p : ℝ) ^ 2)) := Finset.sum_le_sum hterm
        _ = ((n : ℝ) / 5) * ∑ p ∈ P_hi, (1 : ℝ) / ((p : ℝ) ^ 2) := by rw [← Finset.mul_sum]
        _ ≤ ((n : ℝ) / 5) * ∑ m ∈ Finset.Icc 300 n, (1 : ℝ) / ((m : ℝ) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg hPhi_sub fun _ _ _ => by positivity
        _ ≤ ((n : ℝ) / 5) * (1 / ((300 : ℝ) - 1)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have h2 := sum_inv_sq_le (a := 300) (b := n) (by omega)
            have h3 : (1 : ℝ) / (((300 - 1 : ℕ) : ℝ)) = 1 / ((300 : ℝ) - 1) := by norm_num
            linarith
        _ = ((n : ℝ) / 5) * (1 / 299 : ℝ) := by norm_num
    rw [hsplit] at hsum1
    have hnum : (16 : ℝ) * (((n : ℝ) / 15) * (16087 / 1000000 : ℝ) + ((n : ℝ) / 5) * (1 / 299 : ℝ)) ≤
        (29 / 1000 : ℝ) * (n : ℝ) := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    linarith
  have hcard_union : (S_all.card : ℝ) ≤ (S7.card : ℝ) + (S11.card : ℝ) + (S13.card : ℝ) + (S_rem.card : ℝ) := by
    have h1 : S_all.card ≤ S7.card + S11.card + S13.card + S_rem.card := by
      calc S_all.card ≤ (S7 ∪ S11 ∪ S13 ∪ S_rem).card := Finset.card_le_card hsub
        _ ≤ (S7 ∪ S11 ∪ S13).card + S_rem.card := Finset.card_union_le _ _
        _ ≤ (S7 ∪ S11).card + S13.card + S_rem.card := by linarith [Finset.card_union_le (S7 ∪ S11) S13]
        _ ≤ S7.card + S11.card + S13.card + S_rem.card := by linarith [Finset.card_union_le S7 S11]
    exact_mod_cast h1
  have hnum_tot : (n : ℝ) / 105 + (n : ℝ) / 165 + (n : ℝ) / 195 + (29 / 1000 : ℝ) * (n : ℝ) ≤
      (5 / 100 : ℝ) * (n : ℝ) := by
    have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  linarith

/-- Combined `C_6(n)` bound for `rho a < 3/4`: `N_{C_6}(rho a) ≤ (13/100) * rho a * n + E * √n + 20000`. -/
lemma N_C6_bound_lt_three_fourths :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ n : ℕ, ∀ t : ℝ, 0 < t → t < 3 / 4 →
      ((((Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ rho x ≤ t).card : ℝ) ≤
        (13 / 100 : ℝ) * t * (n : ℝ) + E * Real.sqrt (n : ℝ) + 20000) := by
  obtain ⟨E1, hE1, h1⟩ := rankin_C6_k8
  obtain ⟨E2, hE2, h2⟩ := rankin_C30_k12
  refine ⟨max E1 E2, le_max_of_le_left hE1, fun n t ht0 ht34 => ?_⟩
  by_cases hts : t ≤ 17 / 25
  · have hb := h1 n t ht0
    have hpow : t ^ 7 ≤ (17 / 25 : ℝ) ^ 7 := pow_le_pow_left₀ ht0.le hts 7
    have hnum : (41 / 30 : ℝ) * t ^ 8 ≤ (13 / 100 : ℝ) * t := by
      have : (41 / 30 : ℝ) * (17 / 25 : ℝ) ^ 7 ≤ 13 / 100 := by norm_num
      have : t ^ 8 = t * t ^ 7 := by ring
      nlinarith
    have hE : E1 * Real.sqrt (n : ℝ) ≤ max E1 E2 * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
    nlinarith
  · push Not at hts
    let S_t := (Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ rho x ≤ t
    let S_no5 := (Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x ∧ ¬ 5 ∣ x) ∧ rho x ≤ (3 / 4 : ℝ)
    let S_5 := (Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x ∧ 5 ∣ x) ∧ rho x ≤ (3 / 4 : ℝ)
    have hsub : S_t ⊆ S_no5 ∪ S_5 := by
      intro x hx
      simp only [S_t, S_no5, S_5, Finset.mem_union, Finset.mem_filter] at hx ⊢
      by_cases h5 : 5 ∣ x
      · right; exact ⟨hx.1, ⟨hx.2.1.1, hx.2.1.2, h5⟩, hx.2.2.trans ht34.le⟩
      · left; exact ⟨hx.1, ⟨hx.2.1.1, hx.2.1.2, h5⟩, hx.2.2.trans ht34.le⟩
    have hcard_le : (S_t.card : ℝ) ≤ (S_no5.card : ℝ) + (S_5.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hb2 := h2 n
    have hb5 := subcase_1b_div5 n
    have hnum : (3 / 100 : ℝ) + (5 / 100 : ℝ) ≤ (13 / 100 : ℝ) * t := by linarith
    have hE : E2 * Real.sqrt (n : ℝ) ≤ max E1 E2 * Real.sqrt (n : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
    nlinarith

/-! ## 6. Even-Side Markov + Threshold Combinatorics + KST Asymptotics -/

/-- Exact count of `{x ∈ Icc 1 n : 2 ∣ x ∨ 3 ∣ x}` equals `threshold n = n/2 + n/3 - n/6`. -/
lemma card_filter_dvd2_or_dvd3 (n : ℕ) :
    ((Finset.Icc 1 n).filter fun x => 2 ∣ x ∨ 3 ∣ x).card = threshold n := by
  have hmul : ∀ d : ℕ, 0 < d → ((Finset.Icc 1 n).filter fun x => d ∣ x).card = n / d := by
    intro d hd
    have heq : ((Finset.Icc 1 n).filter fun x => d ∣ x).card = (Finset.Icc 1 (n / d)).card := by
      refine Finset.card_bij (fun x _ => x / d) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_Icc] at hx ⊢
        exact ⟨Nat.div_pos (Nat.le_of_dvd hx.1.1 hx.2) hd, Nat.div_le_div_right hx.1.2⟩
      · intro x₁ hx₁ x₂ hx₂ h
        have h1 := (Finset.mem_filter.mp hx₁).2
        have h2 := (Finset.mem_filter.mp hx₂).2
        calc x₁ = d * (x₁ / d) := (Nat.mul_div_cancel' h1).symm
          _ = d * (x₂ / d) := by rw [h]
          _ = x₂ := Nat.mul_div_cancel' h2
      · intro y hy
        simp only [Finset.mem_Icc] at hy
        refine ⟨d * y, ?_, Nat.mul_div_cancel_left y hd⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hd.ne' (by omega)), ?_⟩, dvd_mul_right d y⟩
        have := (Nat.le_div_iff_mul_le hd).mp hy.2; rwa [mul_comm] at this
    simpa using heq
  let S2 := (Finset.Icc 1 n).filter fun x => 2 ∣ x
  let S3 := (Finset.Icc 1 n).filter fun x => 3 ∣ x
  have hunion : ((Finset.Icc 1 n).filter fun x => 2 ∣ x ∨ 3 ∣ x) = S2 ∪ S3 := by
    ext x; simp [S2, S3, and_or_left]
  have hinter : S2 ∩ S3 = (Finset.Icc 1 n).filter fun x => 6 ∣ x := by
    ext x; simp only [S2, S3, Finset.mem_inter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hx, h2⟩, ⟨_, h3⟩⟩
      exact ⟨hx, Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 h3⟩
    · rintro ⟨hx, h6⟩
      exact ⟨⟨hx, (by decide : 2 ∣ 6).trans h6⟩, ⟨hx, (by decide : 3 ∣ 6).trans h6⟩⟩
  have hiu := Finset.card_union_add_card_inter S2 S3
  rw [← hunion, hinter, hmul 2 (by norm_num), hmul 3 (by norm_num), hmul 6 (by norm_num)] at hiu
  unfold threshold
  omega

/-- KST asymptotic inequality: if `|U| ≥ cU * n^(1 - 1/(8l))` and `d ≥ cD * n^(1 - 1/(8l))`,
then eventually `(l - 1) * choose n l < |U| * choose d l`. -/
lemma eventually_kst_rpow (l : ℕ) (hl : 1 ≤ l) {cU cD : ℝ} (hcU : 0 < cU) (hcD : 0 < cD) :
    ∀ᶠ n : ℕ in atTop, ∀ U V d : ℕ,
      V ≤ n →
      cU * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) ≤ (U : ℝ) →
      cD * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) ≤ (d : ℝ) →
      (l - 1) * Nat.choose V l < U * Nat.choose d l := by
  have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
  have hexp_pos : (0 : ℝ) < 1 - 1 / (8 * (l : ℝ)) := by
    have : 1 ≤ (l : ℝ) := by exact_mod_cast hl
    have : 1 / (8 * (l : ℝ)) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  -- Exponent gain: (l + 1) * (1 - 1/(8l)) - l = 7/8 - 1/(8l) ≥ 3/4
  have hgain : (3 / 4 : ℝ) ≤ (1 - 1 / (8 * (l : ℝ))) + (l : ℝ) * (1 - 1 / (8 * (l : ℝ))) - (l : ℝ) := by
    have h1 : (l : ℝ) * (1 / (8 * (l : ℝ))) = 1 / 8 := by field_simp
    have h2 : 1 / (8 * (l : ℝ)) ≤ 1 / 8 := by
      have : 1 ≤ (l : ℝ) := by exact_mod_cast hl
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    nlinarith
  -- Eventually cD * n^(1 - 1/(8l)) ≥ 2 * l and n^(3/4) > l * l! / (cU * (cD/2)^l)
  let K : ℝ := ((l : ℝ) * (Nat.factorial l : ℝ)) / (cU * (cD / 2) ^ l)
  have hK_pos : 0 < K := by positivity
  have h1 : ∀ᶠ n : ℕ in atTop, 2 * (l : ℝ) ≤ cD * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) := by
    have htend : Tendsto (fun n : ℕ => cD * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ)))) atTop atTop :=
      Tendsto.const_mul_atTop hcD
        ((tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop)
    exact htend.eventually_ge_atTop (2 * (l : ℝ))
  have h2 : ∀ᶠ n : ℕ in atTop, K < (n : ℝ) ^ (3 / 4 : ℝ) := by
    have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (3 / 4 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    exact htend.eventually_gt_atTop K
  have h3 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  filter_upwards [h1, h2, h3] with n hn1 hn2 hn3
  intro U V d hVn hU hd
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hd_ge2l : 2 * l ≤ d := by
    have : (2 * l : ℝ) ≤ (d : ℝ) := by linarith
    exact_mod_cast this
  -- Upper bound on LHS: (l - 1) * choose V l ≤ l * n^l
  have hlhs : ((l - 1 : ℕ) * Nat.choose V l : ℝ) ≤ (l : ℝ) * (n : ℝ) ^ l := by
    have hch : Nat.choose V l ≤ V ^ l := by
      calc Nat.choose V l ≤ Nat.descFactorial V l := Nat.choose_le_descFactorial V l
        _ ≤ V ^ l := Nat.descFactorial_le_pow V l
    have hVn' : V ^ l ≤ n ^ l := Nat.pow_le_pow_left hVn l
    have hlm : l - 1 ≤ l := Nat.sub_le l 1
    exact_mod_cast Nat.mul_le_mul hlm (hch.trans hVn')
  -- Lower bound on choose d l: d.choose l * l! ≥ (d - l)^l ≥ (d/2)^l
  have hdesc : (d - l) ^ l ≤ Nat.descFactorial d l := by
    have hdesc_eq : Nat.descFactorial d l = ∏ i ∈ Finset.range l, (d - i) :=
      Nat.descFactorial_eq_prod_range d l
    rw [hdesc_eq]
    calc (d - l) ^ l = ∏ _i ∈ Finset.range l, (d - l) := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range l, (d - i) := by
          apply Finset.prod_le_prod'
          intro i hi
          have : i < l := Finset.mem_range.mp hi
          omega
  have hch_lb : ((d : ℝ) / 2) ^ l / (Nat.factorial l : ℝ) ≤ (Nat.choose d l : ℝ) := by
    have hfac : Nat.choose d l * Nat.factorial l = Nat.descFactorial d l := by
      rw [mul_comm]; exact (Nat.descFactorial_eq_factorial_mul_choose d l).symm
    have h1' : ((d - l : ℕ) : ℝ) ^ l ≤ (Nat.choose d l : ℝ) * (Nat.factorial l : ℝ) := by
      have : (d - l) ^ l ≤ Nat.choose d l * Nat.factorial l := hfac.symm ▸ hdesc
      exact_mod_cast this
    have hd2 : (d : ℝ) / 2 ≤ ((d - l : ℕ) : ℝ) := by
      have : ((d - l : ℕ) : ℝ) = (d : ℝ) - (l : ℝ) := Nat.cast_sub (by omega)
      rw [this]
      have : (2 * l : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge2l
      linarith
    have h2' : ((d : ℝ) / 2) ^ l ≤ (Nat.choose d l : ℝ) * (Nat.factorial l : ℝ) :=
      (pow_le_pow_left₀ (by positivity) hd2 l).trans h1'
    exact (div_le_iff₀ (by positivity)).mpr h2'
  have hrhs : (cU * (cD / 2) ^ l / (Nat.factorial l : ℝ)) * (n : ℝ) ^ ((l : ℝ) + 3 / 4) ≤
      ((U * Nat.choose d l : ℕ) : ℝ) := by
    have hpow_d : (cD / 2) ^ l * ((n : ℝ) ^ (1 - 1 / (8 * (l : ℝ)))) ^ l ≤ ((d : ℝ) / 2) ^ l := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      linarith
    have hcomb : (cU * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ)))) *
        (((cD / 2) ^ l * ((n : ℝ) ^ (1 - 1 / (8 * (l : ℝ)))) ^ l) / (Nat.factorial l : ℝ)) ≤
        (U : ℝ) * (Nat.choose d l : ℝ) := by
      apply mul_le_mul hU ((div_le_div_of_nonneg_right hpow_d (by positivity)).trans hch_lb)
        (by positivity) (by positivity)
    have hrpow_id : (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) * ((n : ℝ) ^ (1 - 1 / (8 * (l : ℝ)))) ^ l =
        (n : ℝ) ^ ((1 - 1 / (8 * (l : ℝ))) + (l : ℝ) * (1 - 1 / (8 * (l : ℝ)))) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_pos.le,
        ← Real.rpow_add hn_pos, mul_comm (1 - 1 / (8 * (l : ℝ))) (l : ℝ)]
    have hmon : (n : ℝ) ^ ((l : ℝ) + 3 / 4) ≤
        (n : ℝ) ^ ((1 - 1 / (8 * (l : ℝ))) + (l : ℝ) * (1 - 1 / (8 * (l : ℝ)))) :=
      Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
    have hcast : ((U * Nat.choose d l : ℕ) : ℝ) = (U : ℝ) * (Nat.choose d l : ℝ) := by push_cast; rfl
    rw [hcast]
    calc (cU * (cD / 2) ^ l / (Nat.factorial l : ℝ)) * (n : ℝ) ^ ((l : ℝ) + 3 / 4)
        ≤ (cU * (cD / 2) ^ l / (Nat.factorial l : ℝ)) *
            (n : ℝ) ^ ((1 - 1 / (8 * (l : ℝ))) + (l : ℝ) * (1 - 1 / (8 * (l : ℝ)))) :=
          mul_le_mul_of_nonneg_left hmon (by positivity)
      _ = (cU * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ)))) *
            (((cD / 2) ^ l * ((n : ℝ) ^ (1 - 1 / (8 * (l : ℝ)))) ^ l) / (Nat.factorial l : ℝ)) := by
          rw [← hrpow_id]; ring
      _ ≤ (U : ℝ) * (Nat.choose d l : ℝ) := hcomb
  have hstrict : (l : ℝ) * (n : ℝ) ^ l <
      (cU * (cD / 2) ^ l / (Nat.factorial l : ℝ)) * (n : ℝ) ^ ((l : ℝ) + 3 / 4) := by
    rw [Real.rpow_add hn_pos, Real.rpow_natCast]
    have hK_mul : (l : ℝ) < (cU * (cD / 2) ^ l / (Nat.factorial l : ℝ)) * (n : ℝ) ^ (3 / 4 : ℝ) := by
      have hfac_pos : (0 : ℝ) < (Nat.factorial l : ℝ) := by positivity
      have hcd_pos : 0 < cU * (cD / 2) ^ l := by positivity
      have hmul := (div_lt_iff₀ hcd_pos).mp hn2
      have : (l : ℝ) * (Nat.factorial l : ℝ) < (cU * (cD / 2) ^ l) * (n : ℝ) ^ (3 / 4 : ℝ) := by
        linarith
      calc (l : ℝ) = ((l : ℝ) * (Nat.factorial l : ℝ)) / (Nat.factorial l : ℝ) := by field_simp
        _ < ((cU * (cD / 2) ^ l) * (n : ℝ) ^ (3 / 4 : ℝ)) / (Nat.factorial l : ℝ) :=
            div_lt_div_of_pos_right this hfac_pos
        _ = _ := by ring
    have hnl_pos : (0 : ℝ) < (n : ℝ) ^ l := pow_pos hn_pos l
    calc (l : ℝ) * (n : ℝ) ^ l
        < ((cU * (cD / 2) ^ l / (Nat.factorial l : ℝ)) * (n : ℝ) ^ (3 / 4 : ℝ)) * (n : ℝ) ^ l :=
          mul_lt_mul_of_pos_right hK_mul hnl_pos
      _ = _ := by ring
  have hfinal : (((l - 1) * Nat.choose V l : ℕ) : ℝ) < ((U * Nat.choose d l : ℕ) : ℝ) := by
    have hc : (((l - 1) * Nat.choose V l : ℕ) : ℝ) = ((l - 1 : ℕ) * Nat.choose V l : ℝ) := by push_cast; rfl
    rw [hc]
    exact lt_of_le_of_lt hlhs (lt_of_lt_of_le hstrict hrhs)
  exact_mod_cast hfinal

/-! ## 7. Main Theorem: Erdős Problem 883 Part (ii) (`erdos_883_part_ii`) -/

set_option maxHeartbeats 600000 in
/-- Erdős Problem 883, Part (ii) (Sárközy [Sa99]):
for every `l ≥ 1`, eventually every `A ⊆ {1, ..., n}` with
`|A| > ⌊n/2⌋ + ⌊n/3⌋ - ⌊n/6⌋` contains `K_{1,l,l}` in `coprimeGraph.induce A`. -/
theorem erdos_883_part_ii (l : ℕ) (hl : 1 ≤ l) :
    ∀ᶠ n in atTop, ∀ A ⊆ Finset.Icc 1 n, threshold n < A.card →
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (![1, l, l] i))).IsContained
        (coprimeGraph.induce (A : Set ℕ)) := by
  classical
  -- Extract all asymptotic bounds independent of A
  obtain ⟨C_rho, hC_rho_pos, hrho_lb⟩ := rho_ge_const_rpow (k := 8 * l) (by omega)
  obtain ⟨E_C6, hE_C6, hC6_bound⟩ := N_C6_bound_lt_three_fourths
  obtain ⟨E_odd, hE_odd, hodd_bound⟩ := rankin_odd_k8
  -- KST conditions for Case 1 and Case 2
  have hkst1 := eventually_kst_rpow l hl
    (cU := C_rho / 100) (cD := C_rho / 600) (by positivity) (by positivity)
  have hkst2 := eventually_kst_rpow l hl
    (cU := 1 / 200) (cD := 1 / 500) (by norm_num) (by norm_num)
  -- Error domination for Case 1: all O(n^(3/4)) terms beaten by (1/1000) * C_rho * n^(1 - 1/(8l))
  -- Note 1 - 1/(8l) ≥ 7/8 = 3/4 + 1/8!
  have h18_tend : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have h14_tend : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 4 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  -- Universal error constant for Case 1 & Case 2 (opaque so whnf never unfolds 2^65536!)
  obtain ⟨C_om, hC_om_pos, hC_om_eq⟩ : ∃ C : ℝ, 0 < C ∧ C = (2 : ℝ) ^ (2 ^ 16) :=
    ⟨(2 : ℝ) ^ (2 ^ 16), by positivity, rfl⟩
  let B_err : ℝ := (E_C6 + E_odd + 100 * C_om + 20 * C_om ^ 2 + 30000)
  have hB_err_pos : 0 < B_err := by positivity
  have hdom1 : ∀ᶠ n : ℕ in atTop,
      B_err * (n : ℝ) ^ (3 / 4 : ℝ) ≤ (1 / 1000 : ℝ) * C_rho * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) := by
    have hgt : ∀ᶠ n : ℕ in atTop, B_err / ((1 / 1000 : ℝ) * C_rho) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
      h18_tend.eventually_ge_atTop _
    filter_upwards [hgt, eventually_ge_atTop 1] with n hn hge1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge1
    have hexp : (3 / 4 : ℝ) + 1 / 8 ≤ 1 - 1 / (8 * (l : ℝ)) := by
      have : 1 ≤ (l : ℝ) := by exact_mod_cast hl
      have : 1 / (8 * (l : ℝ)) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hmon : (n : ℝ) ^ ((3 / 4 : ℝ) + 1 / 8) ≤ (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le hn1 hexp
    rw [Real.rpow_add hn_pos] at hmon
    have h1 : B_err ≤ ((1 / 1000 : ℝ) * C_rho) * (n : ℝ) ^ (1 / 8 : ℝ) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < (1 / 1000 : ℝ) * C_rho)).mp hn
      linarith
    calc B_err * (n : ℝ) ^ (3 / 4 : ℝ)
        ≤ (((1 / 1000 : ℝ) * C_rho) * (n : ℝ) ^ (1 / 8 : ℝ)) * (n : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((1 / 1000 : ℝ) * C_rho) * ((n : ℝ) ^ (3 / 4 : ℝ) * (n : ℝ) ^ (1 / 8 : ℝ)) := by ring
      _ ≤ ((1 / 1000 : ℝ) * C_rho) * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) :=
          mul_le_mul_of_nonneg_left hmon (by positivity)
  have hdom2 : ∀ᶠ n : ℕ in atTop,
      B_err * (n : ℝ) ^ (3 / 4 : ℝ) ≤ (1 / 1000 : ℝ) * (n : ℝ) := by
    have hgt : ∀ᶠ n : ℕ in atTop, B_err / (1 / 1000 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      h14_tend.eventually_ge_atTop _
    filter_upwards [hgt, eventually_ge_atTop 1] with n hn hge1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have h1 : B_err ≤ (1 / 1000 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have := (div_le_iff₀ (by norm_num : (0 : ℝ) < (1 / 1000 : ℝ))).mp hn
      linarith
    calc B_err * (n : ℝ) ^ (3 / 4 : ℝ)
        ≤ ((1 / 1000 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ)) * (n : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (1 / 1000 : ℝ) * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 : ℝ)) := by ring
      _ = (1 / 1000 : ℝ) * (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
  filter_upwards [hkst1, hkst2, hdom1, hdom2, eventually_ge_atTop 10000] with n hK1 hK2 hD1 hD2 hn10k
  intro A hA hcA
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  -- Helper: rpow monotonicity for n ≥ 1
  have hrpow_le : ∀ {p q : ℝ}, p ≤ q → (n : ℝ) ^ p ≤ (n : ℝ) ^ q :=
    fun h => Real.rpow_le_rpow_of_exponent_le hn_ge1 h
  -- Helper: 2^ω(x) ≤ C_om * n^(1/16) for 1 ≤ x ≤ n
  have hom_le : ∀ x : ℕ, 1 ≤ x → x ≤ n → (2 : ℝ) ^ x.primeFactors.card ≤ C_om * (n : ℝ) ^ (1 / 16 : ℝ) := by
    intro x hx1 hxn
    rw [hC_om_eq]
    have h1 := two_pow_omega_le (k := 16) (by omega) (by omega : 0 < x)
    have h2 : (x : ℝ) ^ ((1 : ℝ) / (16 : ℝ)) ≤ (n : ℝ) ^ (1 / 16 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast hxn) (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  -- Step 1: C_6 ∩ A is nonempty; pick a ∈ C_6 ∩ A maximizing rho
  let D23 := (Finset.Icc 1 n).filter fun x => 2 ∣ x ∨ 3 ∣ x
  let C6 := (Finset.Icc 1 n).filter fun x => ¬ 2 ∣ x ∧ ¬ 3 ∣ x
  have hpart : D23 ∪ C6 = Finset.Icc 1 n := by
    ext x; simp only [D23, C6, Finset.mem_union, Finset.mem_filter]; tauto
  have hdisj_DC : Disjoint D23 C6 := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [D23, C6, Finset.mem_filter] at h1 h2; tauto
  have hD23_card : D23.card = threshold n := card_filter_dvd2_or_dvd3 n
  have hA_split : A.card = (A ∩ D23).card + (A ∩ C6).card := by
    rw [← Finset.card_union_of_disjoint (hdisj_DC.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, hpart, Finset.inter_eq_left.mpr hA]
  have hmissing_lt : (D23 \ A).card < (A ∩ C6).card := by
    have h1 : (D23 \ A).card + (A ∩ D23).card = D23.card := by
      have := Finset.card_sdiff_add_card_inter D23 A
      rwa [Finset.inter_comm] at this
    omega
  have hAC6_ne : (A ∩ C6).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha_mem, ha_max⟩ := Finset.exists_max_image (A ∩ C6) rho hAC6_ne
  have ha_A : a ∈ A := (Finset.mem_inter.mp ha_mem).1
  have ha_C6 : a ∈ C6 := (Finset.mem_inter.mp ha_mem).2
  have ha_Icc : a ∈ Finset.Icc 1 n := (Finset.mem_filter.mp ha_C6).1
  have ha_pos : 0 < a := (Finset.mem_Icc.mp ha_Icc).1
  have ha_le_n : a ≤ n := (Finset.mem_Icc.mp ha_Icc).2
  have ha_n2 : ¬ 2 ∣ a := (Finset.mem_filter.mp ha_C6).2.1
  have ha_n3 : ¬ 3 ∣ a := (Finset.mem_filter.mp ha_C6).2.2
  have ha_odd : Odd a := Nat.odd_iff.mpr (by omega)
  have hrho_a_pos : 0 < rho a := rho_pos ha_pos
  have hrho_a_lb : C_rho * (n : ℝ) ^ (-(1 / (8 * (l : ℝ)))) ≤ rho a := by
    have h1 := hrho_lb a ha_pos
    have hcast8l : (-(1 : ℝ) / ((8 * l : ℕ) : ℝ)) = -(1 / (8 * (l : ℝ))) := by
      push_cast; ring
    rw [hcast8l] at h1
    have h2 : (n : ℝ) ^ (-(1 / (8 * (l : ℝ)))) ≤ (a : ℝ) ^ (-(1 / (8 * (l : ℝ)))) := by
      rw [Real.rpow_neg hn_pos.le, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast ha_le_n) (by positivity))
    exact (mul_le_mul_of_nonneg_left h2 hC_rho_pos.le).trans h1
  have hrho_a_n_lb : C_rho * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) ≤ rho a * (n : ℝ) := by
    have h1 : (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) = (n : ℝ) ^ (-(1 / (8 * (l : ℝ)))) * (n : ℝ) := by
      have hsub : (1 : ℝ) - 1 / (8 * (l : ℝ)) = -(1 / (8 * (l : ℝ))) + 1 := by ring
      rw [hsub, Real.rpow_add hn_pos, Real.rpow_one]
    rw [h1, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hrho_a_lb hn_pos.le
  -- Split at rho a < 3/4 vs 3/4 ≤ rho a!
  by_cases hcase : rho a < 3 / 4
  · /- ==================== CASE 1: rho a < 3/4 ==================== -/
    -- Bound missing evens (E6 \ A) and missing mult-of-3 (M3 \ A) by N_{C6}(rho a)
    let E6 := (Finset.Icc 1 n).filter fun x => 2 ∣ x ∧ ¬ 3 ∣ x
    let M3 := (Finset.Icc 1 n).filter fun x => ¬ 2 ∣ x ∧ 3 ∣ x
    have hE6_sub_D : E6 ⊆ D23 := by
      intro x hx; simp only [E6, D23, Finset.mem_filter] at hx ⊢; exact ⟨hx.1, Or.inl hx.2.1⟩
    have hM3_sub_D : M3 ⊆ D23 := by
      intro x hx; simp only [M3, D23, Finset.mem_filter] at hx ⊢; exact ⟨hx.1, Or.inr hx.2.2⟩
    have hdisj_EM : Disjoint (E6 \ A) (M3 \ A) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      have h1' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2.1
      have h2' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2.1
      exact h2' h1'
    have hbc_lt : (E6 \ A).card + (M3 \ A).card < (A ∩ C6).card := by
      have hu : (E6 \ A) ∪ (M3 \ A) ⊆ D23 \ A := by
        intro x hx; simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢
        rcases hx with ⟨h, hna⟩ | ⟨h, hna⟩
        · exact ⟨hE6_sub_D h, hna⟩
        · exact ⟨hM3_sub_D h, hna⟩
      rw [← Finset.card_union_of_disjoint hdisj_EM]
      exact (Finset.card_le_card hu).trans_lt hmissing_lt
    have hAC6_sub_N : A ∩ C6 ⊆ (Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ rho x ≤ rho a := by
      intro x hx
      have hxC6 := (Finset.mem_inter.mp hx).2
      simp only [C6, Finset.mem_filter] at hxC6 ⊢
      exact ⟨hxC6.1, hxC6.2, ha_max x hx⟩
    have hbc_bound : ((E6 \ A).card : ℝ) + ((M3 \ A).card : ℝ) ≤
        (13 / 100 : ℝ) * rho a * (n : ℝ) + E_C6 * Real.sqrt (n : ℝ) + 20000 := by
      have h1 : ((E6 \ A).card : ℝ) + ((M3 \ A).card : ℝ) ≤
          (((Finset.Icc 1 n).filter fun x => (¬ 2 ∣ x ∧ ¬ 3 ∣ x) ∧ rho x ≤ rho a).card : ℝ) := by
        exact_mod_cast (hbc_lt.le).trans (Finset.card_le_card hAC6_sub_N)
      exact h1.trans (hC6_bound n (rho a) hrho_a_pos hcase)
    -- Even-side ambient set E_a = {k ∈ Icc 1 (n/2) : ¬ 3 ∣ k ∧ Coprime k a}
    let Pa := insert 3 a.primeFactors
    have h3_nmem : 3 ∉ a.primeFactors := by
      intro h; exact ha_n3 (Nat.dvd_of_mem_primeFactors h)
    have hPa_pr : ∀ p ∈ Pa, Nat.Prime p := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · norm_num
      · exact Nat.prime_of_mem_primeFactors hp'
    have hPa_prod : ∏ p ∈ Pa, (1 - 1 / (p : ℝ)) = (2 / 3 : ℝ) * rho a := by
      rw [Finset.prod_insert h3_nmem, ← rho_eq_prod ha_pos]; norm_num
    have hPa_card : Pa.card = a.primeFactors.card + 1 := Finset.card_insert_of_notMem h3_nmem
    let E_a := (Finset.Icc 1 (n / 2)).filter fun k => ∀ p ∈ Pa, ¬ p ∣ k
    have hEa_card : (E_a.card : ℝ) ≥ (1 / 3 : ℝ) * rho a * (n : ℝ) - 1 - 2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ) := by
      have hleg := (abs_le.mp (coprimeCount_nat_legendre_le hPa_pr (Finset.insert_nonempty _ _) (n / 2))).1
      change -(2 : ℝ) ^ Pa.card ≤ (E_a.card : ℝ) - ((n / 2 : ℕ) : ℝ) * (∏ p ∈ Pa, (1 - 1 / (p : ℝ))) at hleg
      rw [hPa_prod, hPa_card, pow_succ] at hleg
      have hhalf : (n : ℝ) / 2 - 1 ≤ ((n / 2 : ℕ) : ℝ) := by
        have h1 : n ≤ 2 * (n / 2) + 1 := by omega
        have h2 : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
        linarith
      have h2om := hom_le a ha_pos ha_le_n
      have hrho1 : rho a ≤ 1 := rho_le_one a
      nlinarith
    -- Filter out k ∈ E_a with ∑_{p ∈ oddPrimes k} 1/p > 1/5
    let oddP : ℕ → Finset ℕ := fun k => k.primeFactors.filter (· ≠ 2)
    let badE := E_a.filter fun k => (1 / 5 : ℝ) < ∑ p ∈ oddP k, (1 : ℝ) / (p : ℝ)
    let Q := Nat.sqrt (Nat.sqrt n)
    have hQ_pos : 10 ≤ Q := by
      have h1 : 100 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
      exact Nat.le_sqrt.mpr (by omega)
    have hQ_le : (Q : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : Q ^ 4 ≤ n := by
        have ha : Q * Q ≤ Nat.sqrt n := Nat.sqrt_le _
        have hb : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le _
        have hc : (Q * Q) * (Q * Q) ≤ n := (Nat.mul_le_mul ha ha).trans hb
        simpa [pow_succ, mul_assoc] using hc
      have h2 : ((Q : ℝ) ^ (4 : ℝ)) ≤ (n : ℝ) := by
        rw [Real.rpow_ofNat]; exact_mod_cast h1
      calc (Q : ℝ) = ((Q : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h2 (by norm_num)
    have hQ_ge : (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) ≤ (Q : ℝ) := by
      have h1 : n < (Q + 1) ^ 4 := by
        have ha : Nat.sqrt n < (Q + 1) * (Q + 1) := Nat.lt_succ_sqrt _
        have hb : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt _
        have hc : Nat.sqrt n + 1 ≤ (Q + 1) * (Q + 1) := ha
        have hd : n < ((Q + 1) * (Q + 1)) * ((Q + 1) * (Q + 1)) :=
          hb.trans_le (Nat.mul_le_mul hc hc)
        simpa [pow_succ, mul_assoc] using hd
      have h2 : (n : ℝ) ≤ ((Q : ℝ) + 1) ^ (4 : ℝ) := by
        rw [Real.rpow_ofNat]; exact_mod_cast h1.le
      have h3 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (Q : ℝ) + 1 := by
        calc (n : ℝ) ^ (1 / 4 : ℝ) ≤ (((Q : ℝ) + 1) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by positivity) h2 (by norm_num)
          _ = (Q : ℝ) + 1 := by rw [← Real.rpow_mul (by positivity)]; norm_num
      have hQ10 : (10 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ_pos
      linarith
    have hbadE_bound : (badE.card : ℝ) ≤
        (1 / 6 : ℝ) * rho a * (n : ℝ) + 10 * C_om * (n : ℝ) ^ (5 / 16 : ℝ) + 15 * (n : ℝ) ^ (3 / 4 : ℝ) := by
      -- For every k ∈ E_a, split oddP k at Q: at most 3 primes > Q!
      have htail_k : ∀ k ∈ E_a, ∑ p ∈ (oddP k).filter (fun p => Q < p), (1 : ℝ) / (p : ℝ) ≤ 3 / (Q : ℝ) := by
        intro k hk
        set S_hi := (oddP k).filter (fun p => Q < p)
        have hcard_le3 : S_hi.card ≤ 3 := by
          by_contra hgt3
          have hge4 : 4 ≤ S_hi.card := by omega
          have hk_pos : 0 < k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
          have hk_le : k ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2.trans (Nat.div_le_self n 2)
          have hdvd : (∏ p ∈ S_hi, p) ∣ k := by
            have hsub1 : S_hi ⊆ k.primeFactors :=
              (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
            exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub1).trans (Nat.prod_primeFactors_dvd k)
          have hprod_ge : (Q + 1) ^ 4 ≤ ∏ p ∈ S_hi, p := by
            calc (Q + 1) ^ 4 ≤ (Q + 1) ^ S_hi.card := Nat.pow_le_pow_right (by omega) hge4
              _ = ∏ _p ∈ S_hi, (Q + 1) := by rw [Finset.prod_const]
              _ ≤ ∏ p ∈ S_hi, p := Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp hp).2
          have hlt_n : n < (Q + 1) ^ 4 := by
            have ha : Nat.sqrt n < (Q + 1) * (Q + 1) := Nat.lt_succ_sqrt _
            have hb : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt _
            have hc : Nat.sqrt n + 1 ≤ (Q + 1) * (Q + 1) := ha
            have hd : n < ((Q + 1) * (Q + 1)) * ((Q + 1) * (Q + 1)) :=
              hb.trans_le (Nat.mul_le_mul hc hc)
            simpa [pow_succ, mul_assoc] using hd
          have := (hprod_ge.trans (Nat.le_of_dvd hk_pos hdvd)).trans hk_le
          omega
        calc ∑ p ∈ S_hi, (1 : ℝ) / (p : ℝ)
            ≤ ∑ _p ∈ S_hi, (1 : ℝ) / (Q : ℝ) := by
              apply Finset.sum_le_sum; intro p hp
              have hQp : Q < p := (Finset.mem_filter.mp hp).2
              exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hQp.le)
          _ = (S_hi.card : ℝ) * (1 / (Q : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 3 * (1 / (Q : ℝ)) := by
              have : (S_hi.card : ℝ) ≤ 3 := by exact_mod_cast hcard_le3
              exact mul_le_mul_of_nonneg_right this (by positivity)
          _ = 3 / (Q : ℝ) := by ring
      -- Sum over all k ∈ E_a:
      have hsum_bad : (1 / 5 : ℝ) * (badE.card : ℝ) ≤
          ∑ k ∈ E_a, ∑ p ∈ oddP k, (1 : ℝ) / (p : ℝ) := by
        calc (1 / 5 : ℝ) * (badE.card : ℝ)
            = ∑ _k ∈ badE, (1 / 5 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ k ∈ badE, ∑ p ∈ oddP k, (1 : ℝ) / (p : ℝ) := by
              apply Finset.sum_le_sum; intro k hk
              exact (Finset.mem_filter.mp hk).2.le
          _ ≤ ∑ k ∈ E_a, ∑ p ∈ oddP k, (1 : ℝ) / (p : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity
      have hsum_split : ∑ k ∈ E_a, ∑ p ∈ oddP k, (1 : ℝ) / (p : ℝ) ≤
          (∑ p ∈ (Finset.Icc 5 Q).filter Nat.Prime,
            ((1 : ℝ) / (p : ℝ)) * ((E_a.filter fun k => p ∣ k).card : ℝ)) +
          (E_a.card : ℝ) * (3 / (Q : ℝ)) := by
        have hpt : ∀ k ∈ E_a, ∑ p ∈ oddP k, (1 : ℝ) / (p : ℝ) ≤
            (∑ p ∈ (Finset.Icc 5 Q).filter Nat.Prime, if p ∣ k then (1 : ℝ) / (p : ℝ) else 0) +
            3 / (Q : ℝ) := by
          intro k hk
          have hsp : ∑ p ∈ oddP k, (1 : ℝ) / (p : ℝ) =
              (∑ p ∈ (oddP k).filter (· ≤ Q), (1 : ℝ) / (p : ℝ)) +
              (∑ p ∈ (oddP k).filter (fun p => ¬ p ≤ Q), (1 : ℝ) / (p : ℝ)) := by
            rw [← Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _),
              Finset.filter_union_filter_not_eq]
          rw [hsp]
          have hlo : ∑ p ∈ (oddP k).filter (· ≤ Q), (1 : ℝ) / (p : ℝ) ≤
              ∑ p ∈ (Finset.Icc 5 Q).filter Nat.Prime, if p ∣ k then (1 : ℝ) / (p : ℝ) else 0 := by
            rw [← Finset.sum_filter]
            apply Finset.sum_le_sum_of_subset_of_nonneg _ fun _ _ _ => by positivity
            intro p hp
            simp only [oddP, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
            have hpr := Nat.prime_of_mem_primeFactors hp.1.1
            have hdvd := Nat.dvd_of_mem_primeFactors hp.1.1
            have hne2 : p ≠ 2 := hp.1.2
            have hne3 : p ≠ 3 := by
              intro h3; subst h3
              exact (Finset.mem_filter.mp hk).2 3 (Finset.mem_insert_self _ _) hdvd
            have hp5 : 5 ≤ p := by
              have := hpr.two_le; by_contra hlt5; interval_cases p <;> (try norm_num at hpr) <;> (try contradiction)
            exact ⟨⟨⟨hp5, hp.2⟩, hpr⟩, hdvd⟩
          have hhi_eq : (oddP k).filter (fun p => ¬ p ≤ Q) = (oddP k).filter (fun p => Q < p) := by
            ext p; simp [not_le]
          rw [hhi_eq]
          exact add_le_add hlo (htail_k k hk)
        calc ∑ k ∈ E_a, ∑ p ∈ oddP k, (1 : ℝ) / (p : ℝ)
            ≤ ∑ k ∈ E_a, ((∑ p ∈ (Finset.Icc 5 Q).filter Nat.Prime,
                if p ∣ k then (1 : ℝ) / (p : ℝ) else 0) + 3 / (Q : ℝ)) := Finset.sum_le_sum hpt
          _ = (∑ k ∈ E_a, ∑ p ∈ (Finset.Icc 5 Q).filter Nat.Prime,
                if p ∣ k then (1 : ℝ) / (p : ℝ) else 0) + (E_a.card : ℝ) * (3 / (Q : ℝ)) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          _ = _ := by
              congr 1; rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro p _
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      -- Bound each p ∈ [5, Q]:
      have hlow_sum : ∑ p ∈ (Finset.Icc 5 Q).filter Nat.Prime,
            ((1 : ℝ) / (p : ℝ)) * ((E_a.filter fun k => p ∣ k).card : ℝ) ≤
          ((n : ℝ) / 3) * rho a * (1 / 10 : ℝ) + 2 * C_om * (n : ℝ) ^ (5 / 16 : ℝ) := by
        have hpt_p : ∀ p ∈ (Finset.Icc 5 Q).filter Nat.Prime,
            ((1 : ℝ) / (p : ℝ)) * ((E_a.filter fun k => p ∣ k).card : ℝ) ≤
            ((n : ℝ) / 3) * rho a * ((1 : ℝ) / ((p : ℝ) ^ 2)) + 2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ) := by
          intro p hp
          have hpr : p.Prime := (Finset.mem_filter.mp hp).2
          have hp5 : 5 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          by_cases hpPa : p ∈ Pa
          · have hemp : E_a.filter (fun k => p ∣ k) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro k hk hpk; exact (Finset.mem_filter.mp hk).2 p hpPa hpk
            rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero]; positivity
          · have hcop : ∀ q ∈ Pa, ¬ q ∣ p := by
              intro q hq hqp
              have hqpr := hPa_pr q hq
              have heq := (Nat.prime_dvd_prime_iff_eq hqpr hpr).mp hqp
              exact hpPa (heq ▸ hq)
            have heq : E_a.filter (fun k => p ∣ k) =
                (Finset.Icc 1 (n / 2)).filter fun k => (∀ q ∈ Pa, ¬ q ∣ k) ∧ p ∣ k := by
              ext k; simp [E_a, and_assoc]
            rw [heq, card_coprime_filter_dvd hpr.pos hPa_pr hcop]
            have hleg := (abs_le.mp (coprimeCount_nat_legendre_le hPa_pr (Finset.insert_nonempty _ _)
              ((n / 2) / p))).2
            rw [hPa_prod, hPa_card, pow_succ] at hleg
            have hfl1 : (((n / 2) / p : ℕ) : ℝ) ≤ (n : ℝ) / (2 * (p : ℝ)) := by
              have h1 : ((n / 2) / p) * (2 * p) ≤ n := by
                calc ((n / 2) / p) * (2 * p) = (((n / 2) / p) * p) * 2 := by ring
                  _ ≤ (n / 2) * 2 := Nat.mul_le_mul_right 2 (Nat.div_mul_le_self _ _)
                  _ ≤ n := Nat.div_mul_le_self n 2
              have h2 : (((n / 2) / p : ℕ) : ℝ) * (2 * (p : ℝ)) ≤ (n : ℝ) := by exact_mod_cast h1
              exact (le_div_iff₀ (by positivity)).mpr h2
            have h2om := hom_le a ha_pos ha_le_n
            have hcard_le : (coprimeCount ((n / 2) / p) Pa : ℝ) ≤
                ((n : ℝ) / (3 * (p : ℝ))) * rho a + 2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ) := by
              have hprod_le : (((n / 2) / p : ℕ) : ℝ) * ((2 / 3 : ℝ) * rho a) ≤
                  ((n : ℝ) / (3 * (p : ℝ))) * rho a := by
                have := mul_le_mul_of_nonneg_right hfl1 (by positivity : 0 ≤ (2 / 3 : ℝ) * rho a)
                have hsimp : (n : ℝ) / (2 * (p : ℝ)) * ((2 / 3 : ℝ) * rho a) =
                    (n : ℝ) / (3 * (p : ℝ)) * rho a := by field_simp
                linarith
              nlinarith
            have hinv1 : (1 : ℝ) / (p : ℝ) ≤ 1 := by
              rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ p)
            calc ((1 : ℝ) / (p : ℝ)) * (coprimeCount ((n / 2) / p) Pa : ℝ)
                ≤ ((1 : ℝ) / (p : ℝ)) * (((n : ℝ) / (3 * (p : ℝ))) * rho a + 2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hcard_le (by positivity)
              _ = ((n : ℝ) / 3) * rho a * ((1 : ℝ) / ((p : ℝ) ^ 2)) +
                    ((1 : ℝ) / (p : ℝ)) * (2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ)) := by field_simp
              _ ≤ ((n : ℝ) / 3) * rho a * ((1 : ℝ) / ((p : ℝ) ^ 2)) + 2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ) := by
                  have hnn : 0 ≤ 2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ) := by positivity
                  have := mul_le_mul_of_nonneg_right hinv1 hnn
                  linarith
        -- Bound ∑_{5 ≤ p ≤ Q, prime} 1/p^2 ≤ 1/10
        have hsum_inv_ge5 : ∑ p ∈ (Finset.Icc 5 Q).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / 10 := by
          let A_lo := ((Finset.Icc 5 Q).filter Nat.Prime).filter (· < 100)
          let A_hi := ((Finset.Icc 5 Q).filter Nat.Prime).filter (fun p => ¬ p < 100)
          rw [← Finset.filter_union_filter_not_eq (· < 100) ((Finset.Icc 5 Q).filter Nat.Prime),
            Finset.sum_union (Finset.disjoint_filter_filter_not _ _ _)]
          have hAlo : ∑ p ∈ A_lo, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 89330 / 1000000 := by
            have hsub : A_lo ⊆ (Finset.Ico 5 100).filter Nat.Prime := by
              intro p hp; simp only [A_lo, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hp ⊢
              exact ⟨⟨hp.1.1.1, hp.2⟩, hp.1.2⟩
            exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
              (sum_inv_sq_primesIco_le (by norm_num : 0 < 1000000) check_sum_5_100)
          have hAhi : ∑ p ∈ A_hi, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / 99 := by
            have hsub : A_hi ⊆ Finset.Icc 100 Q := by
              intro p hp; simp only [A_hi, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
              exact ⟨Nat.le_of_not_lt hp.2, hp.1.1.2⟩
            have h1 : ∑ p ∈ A_hi, (1 : ℝ) / ((p : ℝ) ^ 2) ≤
                ∑ p ∈ Finset.Icc 100 Q, (1 : ℝ) / ((p : ℝ) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            have h2 := sum_inv_sq_le (a := 100) (b := Q) (by omega)
            have h3 : (1 : ℝ) / (((100 - 1 : ℕ) : ℝ)) = 1 / 99 := by norm_num
            linarith
          linarith
        have hcard_Q : (((Finset.Icc 5 Q).filter Nat.Prime).card : ℝ) ≤ (Q : ℝ) := by
          have h1 : ((Finset.Icc 5 Q).filter Nat.Prime).card ≤ (Finset.Icc 5 Q).card :=
            Finset.card_filter_le _ _
          have h2 : (Finset.Icc 5 Q).card ≤ Q := by simp
          exact_mod_cast h1.trans h2
        have hQ_rpow : (Q : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) ≤ (n : ℝ) ^ (5 / 16 : ℝ) := by
          calc (Q : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ)
              ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) :=
                mul_le_mul_of_nonneg_right hQ_le (by positivity)
            _ = (n : ℝ) ^ (5 / 16 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        calc ∑ p ∈ (Finset.Icc 5 Q).filter Nat.Prime,
              ((1 : ℝ) / (p : ℝ)) * ((E_a.filter fun k => p ∣ k).card : ℝ)
            ≤ ∑ p ∈ (Finset.Icc 5 Q).filter Nat.Prime,
                (((n : ℝ) / 3) * rho a * ((1 : ℝ) / ((p : ℝ) ^ 2)) + 2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ)) :=
              Finset.sum_le_sum hpt_p
          _ = ((n : ℝ) / 3) * rho a * (∑ p ∈ (Finset.Icc 5 Q).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) ^ 2)) +
              (((Finset.Icc 5 Q).filter Nat.Prime).card : ℝ) * (2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ)) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((n : ℝ) / 3) * rho a * (1 / 10 : ℝ) + 2 * C_om * (n : ℝ) ^ (5 / 16 : ℝ) := by
              have ha1 := mul_le_mul_of_nonneg_left hsum_inv_ge5 (by positivity : 0 ≤ ((n : ℝ) / 3) * rho a)
              have ha2 : (((Finset.Icc 5 Q).filter Nat.Prime).card : ℝ) * (2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ)) ≤
                  2 * C_om * ((Q : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ)) := by
                have := mul_le_mul_of_nonneg_right hcard_Q (by positivity : 0 ≤ 2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ))
                linarith
              have ha3 := mul_le_mul_of_nonneg_left hQ_rpow (by positivity : 0 ≤ 2 * C_om)
              linarith
      -- Bound (E_a.card) * (3 / Q) ≤ 3 * n^(3/4)
      have hEa_le_half : (E_a.card : ℝ) ≤ (n : ℝ) / 2 := by
        have h1 : E_a.card ≤ n / 2 := by
          calc E_a.card ≤ (Finset.Icc 1 (n / 2)).card := Finset.card_filter_le _ _
            _ = n / 2 := by simp
        have h1r : (E_a.card : ℝ) ≤ ((n / 2 : ℕ) : ℝ) := by exact_mod_cast h1
        have h2r : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / ((2 : ℕ) : ℝ) := Nat.cast_div_le
        norm_num at h2r
        linarith
      have htail_tot : (E_a.card : ℝ) * (3 / (Q : ℝ)) ≤ 3 * (n : ℝ) ^ (3 / 4 : ℝ) := by
        have hinvQ : 1 / (Q : ℝ) ≤ 2 / (n : ℝ) ^ (1 / 4 : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        have h34 : (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (3 / 4 : ℝ) := by
          have h1 : (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          conv_lhs => arg 1; rw [h1]
          rw [← Real.rpow_sub hn_pos]; norm_num
        calc (E_a.card : ℝ) * (3 / (Q : ℝ))
            ≤ ((n : ℝ) / 2) * (3 * (2 / (n : ℝ) ^ (1 / 4 : ℝ))) := by
              have h3q : 3 / (Q : ℝ) = 3 * (1 / (Q : ℝ)) := by ring
              have h3m := mul_le_mul_of_nonneg_left hinvQ (by norm_num : (0 : ℝ) ≤ 3)
              have : 3 / (Q : ℝ) ≤ 3 * (2 / (n : ℝ) ^ (1 / 4 : ℝ)) := by linarith
              exact mul_le_mul hEa_le_half this (by positivity) (by positivity)
          _ = 3 * ((n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) := by ring
          _ = 3 * (n : ℝ) ^ (3 / 4 : ℝ) := by rw [h34]
      linarith
    -- Define U = {2*k ∈ A : k ∈ E_a \ badE} and V = {3*m ∈ A : ¬ 2 ∣ m ∧ Coprime m a}
    let U := (E_a \ badE).image (2 * ·) ∩ A
    let V := (Finset.Icc 1 n).filter fun x => x ∈ A ∧ ¬ 2 ∣ x ∧ 3 ∣ x ∧ Nat.Coprime a x
    -- Lower bound on |U|:
    have hU_card : (C_rho / 100 : ℝ) * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) ≤ (U.card : ℝ) := by
      have himg_sub : (E_a \ badE).image (2 * ·) ⊆ E6 := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        have hkE := (Finset.mem_sdiff.mp hk).1
        simp only [E_a, E6, Finset.mem_filter, Finset.mem_Icc] at hkE ⊢
        refine ⟨⟨by omega, by omega⟩, dvd_mul_right 2 k, ?_⟩
        intro h3
        rcases (by norm_num : Nat.Prime 3).dvd_mul.mp h3 with h32 | h3k
        · norm_num at h32
        · exact hkE.2 3 (Finset.mem_insert_self _ _) h3k
      have hmiss_U : ((E_a \ badE).image (2 * ·) \ A).card ≤ (E6 \ A).card :=
        Finset.card_le_card (Finset.sdiff_subset_sdiff himg_sub Finset.Subset.rfl)
      have himg_card : ((E_a \ badE).image (2 * ·)).card = (E_a \ badE).card :=
        Finset.card_image_of_injective _ (fun x y h => by omega)
      have hbad_sub : badE ⊆ E_a := Finset.filter_subset _ _
      have hU_ge_nat : E_a.card ≤ U.card + badE.card + (E6 \ A).card := by
        have h1 : U.card + ((E_a \ badE).image (2 * ·) \ A).card = ((E_a \ badE).image (2 * ·)).card := by
          have := Finset.card_sdiff_add_card_inter ((E_a \ badE).image (2 * ·)) A
          rw [add_comm] at this; exact this
        have h2 : (E_a \ badE).card + badE.card = E_a.card := Finset.card_sdiff_add_card_eq_card hbad_sub
        omega
      have hU_ge : (U.card : ℝ) ≥ (E_a.card : ℝ) - (badE.card : ℝ) - ((E6 \ A).card : ℝ) := by
        have : (E_a.card : ℝ) ≤ (U.card : ℝ) + (badE.card : ℝ) + ((E6 \ A).card : ℝ) := by exact_mod_cast hU_ge_nat
        linarith
      have hE6_le : ((E6 \ A).card : ℝ) ≤
          (13 / 100 : ℝ) * rho a * (n : ℝ) + E_C6 * Real.sqrt (n : ℝ) + 20000 := by
        have : (0 : ℝ) ≤ ((M3 \ A).card : ℝ) := Nat.cast_nonneg _
        linarith
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow]; exact hrpow_le (by norm_num)
      have h16_le : (n : ℝ) ^ (1 / 16 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := hrpow_le (by norm_num)
      have h516_le : (n : ℝ) ^ (5 / 16 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := hrpow_le (by norm_num)
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_zero (n : ℝ)]; exact hrpow_le (by norm_num)
      have herr_tot : 1 + 2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ) + 10 * C_om * (n : ℝ) ^ (5 / 16 : ℝ) +
          15 * (n : ℝ) ^ (3 / 4 : ℝ) + E_C6 * Real.sqrt (n : ℝ) + 20000 ≤
          B_err * (n : ℝ) ^ (3 / 4 : ℝ) := by
        have ht1 : 2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ) ≤ 2 * C_om * (n : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left h16_le (by positivity)
        have ht2 : 10 * C_om * (n : ℝ) ^ (5 / 16 : ℝ) ≤ 10 * C_om * (n : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left h516_le (by positivity)
        have ht3 : E_C6 * Real.sqrt (n : ℝ) ≤ E_C6 * (n : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_le hE_C6
        have ht4 : (0 : ℝ) ≤ (E_odd + 88 * C_om + 20 * C_om ^ 2 + 9984) * (n : ℝ) ^ (3 / 4 : ℝ) := by
          positivity
        dsimp [B_err]
        linarith
      have hU_ge2 : (U.card : ℝ) ≥ (1 / 3 - 1 / 6 - 13 / 100 : ℝ) * rho a * (n : ℝ) - B_err * (n : ℝ) ^ (3 / 4 : ℝ) := by
        linarith
      -- (1/3 - 1/6 - 13/100) = 11/300 > 1/100 + 1/1000!
      have hmain : (11 / 300 : ℝ) * (C_rho * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ)))) ≤
          (11 / 300 : ℝ) * (rho a * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hrho_a_n_lb (by norm_num)
      have hpos_term : (0 : ℝ) ≤ C_rho * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) := by positivity
      linarith
    -- Lower bound on degree of every u ∈ U into V:
    let d1 : ℕ := Nat.ceil ((C_rho / 600 : ℝ) * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))))
    have hd1_ge : (C_rho / 600 : ℝ) * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) ≤ (d1 : ℝ) :=
      Nat.le_ceil _
    have hdeg1 : ∀ u ∈ U, d1 ≤ (V.filter fun v => Nat.Coprime u v).card := by
      intro u hu
      have hu_img := (Finset.mem_inter.mp hu).1
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu_img
      have hkE := (Finset.mem_sdiff.mp hk).1
      have hk_nbad := (Finset.mem_sdiff.mp hk).2
      have hk_pos : 0 < k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkE).1).1
      have hk_le : k ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkE).1).2.trans (Nat.div_le_self n 2)
      have hsum_le15 : ∑ p ∈ oddP k, (1 : ℝ) / (p : ℝ) ≤ 1 / 5 := by
        by_contra hgt; push Not at hgt
        exact hk_nbad (Finset.mem_filter.mpr ⟨hkE, hgt⟩)
      have hoddP_prod : (4 / 5 : ℝ) ≤ ∏ p ∈ oddP k, (1 - 1 / (p : ℝ)) := by
        have hb := bernoulli_prod_one_sub (oddP k) (fun p => 1 / (p : ℝ))
          (fun _ _ => by positivity) (fun p hp => by
            have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
            rw [div_le_one (by positivity)]; linarith)
        linarith
      -- Ambient pool of m ∈ Icc 1 (n/3) coprime to P_u = {2} ∪ a.primeFactors ∪ oddP k
      let Pu := insert 2 (a.primeFactors ∪ oddP k)
      have hPu_pr : ∀ p ∈ Pu, Nat.Prime p := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · norm_num
        · rcases Finset.mem_union.mp hp' with h1 | h2
          · exact Nat.prime_of_mem_primeFactors h1
          · exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp h2).1
      have hPu_prod : (2 / 5 : ℝ) * rho a ≤ ∏ p ∈ Pu, (1 - 1 / (p : ℝ)) := by
        have h2_nmem : 2 ∉ a.primeFactors ∪ oddP k := by
          simp only [Finset.mem_union, oddP, Finset.mem_filter, not_or]
          exact ⟨fun h => ha_n2 (Nat.dvd_of_mem_primeFactors h), fun h => h.2 rfl⟩
        rw [Finset.prod_insert h2_nmem]
        have hu_ge := prod_one_sub_inv_union_ge (S₁ := a.primeFactors) (S₂ := oddP k)
          (fun p hp => Nat.prime_of_mem_primeFactors hp)
          (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
        rw [← rho_eq_prod ha_pos] at hu_ge
        have h1 : (1 - 1 / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
        rw [h1]
        have hm := mul_le_mul_of_nonneg_left hoddP_prod hrho_a_pos.le
        linarith
      have hPu_card : Pu.card ≤ 1 + a.primeFactors.card + k.primeFactors.card := by
        calc Pu.card ≤ 1 + (a.primeFactors ∪ oddP k).card := by
              dsimp only [Pu]
              have := Finset.card_insert_le 2 (a.primeFactors ∪ oddP k); omega
          _ ≤ 1 + (a.primeFactors.card + (oddP k).card) := by
              linarith [Finset.card_union_le a.primeFactors (oddP k)]
          _ ≤ 1 + a.primeFactors.card + k.primeFactors.card := by
              have : (oddP k).card ≤ k.primeFactors.card := Finset.card_filter_le _ _
              omega
      let M_pool := (Finset.Icc 1 (n / 3)).filter fun m => ∀ p ∈ Pu, ¬ p ∣ m
      have hM_pool_img : M_pool.image (3 * ·) ⊆ M3 := by
        intro x hx
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
        simp only [M_pool, M3, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        refine ⟨⟨by omega, by omega⟩, ?_, dvd_mul_right 3 m⟩
        intro h2
        rcases (by norm_num : Nat.Prime 2).dvd_mul.mp h2 with h23 | h2m
        · norm_num at h23
        · exact hm.2 2 (Finset.mem_insert_self _ _) h2m
      have hM_pool_in_V : (M_pool.image (3 * ·)) ∩ A ⊆ V.filter fun v => Nat.Coprime (2 * k) v := by
        intro x hx
        obtain ⟨hx_img, hxA⟩ := Finset.mem_inter.mp hx
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx_img
        simp only [M_pool, V, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
        have hm_n2 : ¬ 2 ∣ m := hm.2 2 (Finset.mem_insert_self _ _)
        have h3m_n2 : ¬ 2 ∣ (3 * m) := by
          intro h2; rcases (by norm_num : Nat.Prime 2).dvd_mul.mp h2 with h23 | h2m
          · norm_num at h23
          · exact hm_n2 h2m
        have hcop_am : Nat.Coprime a m := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          obtain ⟨p, hpr, hpd⟩ := Nat.exists_prime_and_dvd hne
          have hpa : p ∣ a := hpd.trans (Nat.gcd_dvd_left a m)
          have hpm : p ∣ m := hpd.trans (Nat.gcd_dvd_right a m)
          have hp_mem : p ∈ Pu := Finset.mem_insert_of_mem (Finset.mem_union_left _
            (Nat.mem_primeFactors.mpr ⟨hpr, hpa, ha_pos.ne'⟩))
          exact hm.2 p hp_mem hpm
        have hcop_a3 : Nat.Coprime a 3 :=
          ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr ha_n3).symm
        have hcop_km : Nat.Coprime k m := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hne
          obtain ⟨p, hpr, hpd⟩ := Nat.exists_prime_and_dvd hne
          have hpk : p ∣ k := hpd.trans (Nat.gcd_dvd_left k m)
          have hpm : p ∣ m := hpd.trans (Nat.gcd_dvd_right k m)
          by_cases hp2 : p = 2
          · subst hp2; exact hm_n2 hpm
          · have hp_mem : p ∈ Pu := Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpk, hk_pos.ne'⟩, hp2⟩))
            exact hm.2 p hp_mem hpm
        have hcop_k3 : Nat.Coprime k 3 :=
          ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr
            ((Finset.mem_filter.mp hkE).2 3 (Finset.mem_insert_self _ _))).symm
        have hcop_2_3m : Nat.Coprime 2 (3 * m) :=
          (by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr h3m_n2
        exact ⟨⟨⟨by omega, by omega⟩, hxA, h3m_n2, dvd_mul_right 3 m, hcop_a3.mul_right hcop_am⟩,
          hcop_2_3m.mul_left (hcop_k3.mul_right hcop_km)⟩
      have hdeg_nat : M_pool.card ≤ (V.filter fun v => Nat.Coprime (2 * k) v).card + (M3 \ A).card := by
        have h1 : ((M_pool.image (3 * ·)) ∩ A).card + ((M_pool.image (3 * ·)) \ A).card =
            (M_pool.image (3 * ·)).card := by
          have := Finset.card_sdiff_add_card_inter (M_pool.image (3 * ·)) A
          rw [add_comm] at this; exact this
        have h2 : (M_pool.image (3 * ·)).card = M_pool.card :=
          Finset.card_image_of_injective _ (fun x y h => by omega)
        have h3 := Finset.card_le_card hM_pool_in_V
        have h4 : ((M_pool.image (3 * ·)) \ A).card ≤ (M3 \ A).card :=
          Finset.card_le_card (Finset.sdiff_subset_sdiff hM_pool_img Finset.Subset.rfl)
        omega
      have hleg := (abs_le.mp (coprimeCount_nat_legendre_le hPu_pr (Finset.insert_nonempty _ _) (n / 3))).1
      change -(2 : ℝ) ^ Pu.card ≤ (M_pool.card : ℝ) - ((n / 3 : ℕ) : ℝ) * (∏ p ∈ Pu, (1 - 1 / (p : ℝ))) at hleg
      have hthird : (n : ℝ) / 3 - 1 ≤ ((n / 3 : ℕ) : ℝ) := by
        have h1 : n ≤ 3 * (n / 3) + 2 := by omega
        have h2 : (n : ℝ) ≤ 3 * ((n / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast h1
        linarith
      have h2Pu : (2 : ℝ) ^ Pu.card ≤ 2 * C_om ^ 2 * (n : ℝ) ^ (1 / 8 : ℝ) := by
        calc (2 : ℝ) ^ Pu.card
            ≤ (2 : ℝ) ^ (1 + a.primeFactors.card + k.primeFactors.card) :=
              pow_le_pow_right₀ (by norm_num) hPu_card
          _ = 2 * ((2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ k.primeFactors.card) := by
              rw [pow_add, pow_add, pow_one]; ring
          _ ≤ 2 * ((C_om * (n : ℝ) ^ (1 / 16 : ℝ)) * (C_om * (n : ℝ) ^ (1 / 16 : ℝ))) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              exact mul_le_mul (hom_le a ha_pos ha_le_n) (hom_le k hk_pos hk_le) (by positivity) (by positivity)
          _ = 2 * C_om ^ 2 * ((n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ)) := by ring
          _ = 2 * C_om ^ 2 * (n : ℝ) ^ (1 / 8 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      have hM3_le : ((M3 \ A).card : ℝ) ≤
          (13 / 100 : ℝ) * rho a * (n : ℝ) + E_C6 * Real.sqrt (n : ℝ) + 20000 := by
        have : (0 : ℝ) ≤ ((E6 \ A).card : ℝ) := Nat.cast_nonneg _
        linarith
      have hdeg_r : (C_rho / 600 : ℝ) * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) ≤
          ((V.filter fun v => Nat.Coprime (2 * k) v).card : ℝ) := by
        have hdeg_cast : (M_pool.card : ℝ) ≤
            ((V.filter fun v => Nat.Coprime (2 * k) v).card : ℝ) + ((M3 \ A).card : ℝ) := by
          exact_mod_cast hdeg_nat
        have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow]; exact hrpow_le (by norm_num)
        have h18_le : (n : ℝ) ^ (1 / 8 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := hrpow_le (by norm_num)
        have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_zero (n : ℝ)]; exact hrpow_le (by norm_num)
        have herr_tot : 1 + 2 * C_om ^ 2 * (n : ℝ) ^ (1 / 8 : ℝ) + E_C6 * Real.sqrt (n : ℝ) + 20000 ≤
            B_err * (n : ℝ) ^ (3 / 4 : ℝ) := by
          have ht1 : 2 * C_om ^ 2 * (n : ℝ) ^ (1 / 8 : ℝ) ≤ 2 * C_om ^ 2 * (n : ℝ) ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left h18_le (by positivity)
          have ht2 : E_C6 * Real.sqrt (n : ℝ) ≤ E_C6 * (n : ℝ) ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_le hE_C6
          have ht3 : (0 : ℝ) ≤ (E_odd + 100 * C_om + 18 * C_om ^ 2 + 9999) * (n : ℝ) ^ (3 / 4 : ℝ) := by
            positivity
          dsimp [B_err]
          linarith
        have hprod_le1 : ∏ p ∈ Pu, (1 - 1 / (p : ℝ)) ≤ 1 := prod_one_sub_inv_le_one hPu_pr
        have hprod_nn : 0 ≤ ∏ p ∈ Pu, (1 - 1 / (p : ℝ)) := prod_one_sub_inv_nonneg hPu_pr
        have hmp1 : ((n : ℝ) / 3 - 1) * (∏ p ∈ Pu, (1 - 1 / (p : ℝ))) ≤
            ((n / 3 : ℕ) : ℝ) * (∏ p ∈ Pu, (1 - 1 / (p : ℝ))) :=
          mul_le_mul_of_nonneg_right hthird hprod_nn
        have hmp2 : ((n : ℝ) / 3) * ((2 / 5 : ℝ) * rho a) ≤ ((n : ℝ) / 3) * (∏ p ∈ Pu, (1 - 1 / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hPu_prod (by positivity)
        have hmp3 : (2 / 15 : ℝ) * (rho a * (n : ℝ)) - 1 ≤ ((n / 3 : ℕ) : ℝ) * (∏ p ∈ Pu, (1 - 1 / (p : ℝ))) := by
          linarith
        have hmain : (1 / 300 : ℝ) * (C_rho * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ)))) ≤
            (1 / 300 : ℝ) * (rho a * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hrho_a_n_lb (by norm_num)
        have hpos_term : (0 : ℝ) ≤ C_rho * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) := by positivity
        linarith
      exact Nat.ceil_le.mpr hdeg_r
    have hV_le : V.card ≤ n := by
      calc V.card ≤ (Finset.Icc 1 n).card := Finset.card_filter_le _ _
        _ = n := by simp
    have hkst_apply := hK1 U.card V.card d1 hV_le hU_card hd1_ge
    obtain ⟨SU, TV, hSU_U, hTV_V, hSU_card, hTV_card, hUV⟩ :=
      exists_kll_of_min_deg Nat.Coprime U V l d1 hl hdeg1 hkst_apply
    have hU_sub_A : U ⊆ A := Finset.inter_subset_right
    have hV_sub_A : V ⊆ A := fun v hv => (Finset.mem_filter.mp hv).2.1
    have hU_even : ∀ u ∈ U, 2 ∣ u := by
      intro u hu
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hu).1
      exact dvd_mul_right 2 k
    have hV_n2 : ∀ v ∈ V, ¬ 2 ∣ v := fun v hv => (Finset.mem_filter.mp hv).2.2.1
    have hV_3 : ∀ v ∈ V, 3 ∣ v := fun v hv => (Finset.mem_filter.mp hv).2.2.2.1
    have ha_U : ∀ u ∈ SU, Nat.Coprime a u := by
      intro u hu
      have hu_img := (Finset.mem_inter.mp (hSU_U hu)).1
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hu_img
      have hkE := (Finset.mem_sdiff.mp hk).1
      have hcop_a2 : Nat.Coprime a 2 :=
        ((by norm_num : Nat.Prime 2).coprime_iff_not_dvd.mpr ha_n2).symm
      have hcop_ak : Nat.Coprime a k := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        obtain ⟨p, hpr, hpd⟩ := Nat.exists_prime_and_dvd hne
        have hpa : p ∣ a := hpd.trans (Nat.gcd_dvd_left a k)
        have hpk : p ∣ k := hpd.trans (Nat.gcd_dvd_right a k)
        have hp_mem : p ∈ Pa := Finset.mem_insert_of_mem
          (Nat.mem_primeFactors.mpr ⟨hpr, hpa, ha_pos.ne'⟩)
        exact (Finset.mem_filter.mp hkE).2 p hp_mem hpk
      exact hcop_a2.mul_right hcop_ak
    have ha_V : ∀ v ∈ TV, Nat.Coprime a v := fun v hv =>
      (Finset.mem_filter.mp (hTV_V hv)).2.2.2.2
    refine isContained_K1ll_of_sets ha_A (hSU_U.trans hU_sub_A) (hTV_V.trans hV_sub_A)
      hSU_card hTV_card ?_ ?_ ?_ ha_U ha_V hUV
    · intro h; exact ha_n2 (hU_even a (hSU_U h))
    · intro h; exact ha_n3 (hV_3 a (hTV_V h))
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact hV_n2 x (hTV_V hx2) (hU_even x (hSU_U hx1))
  · /- ==================== CASE 2: 3/4 ≤ rho a ==================== -/
    push Not at hcase
    let S := A.filter fun x => Nat.Coprime a x
    let S_E := S.filter fun x => 2 ∣ x
    let S_O := S.filter fun x => Odd x
    let V := S.erase a
    let U := S_O.filter fun y => 1 < y ∧ (9 / 20 : ℝ) ≤ rho y
    -- Bound |(Icc 1 n) \ A| ≤ n/3 + 2
    have hcomp_le : (((Finset.Icc 1 n) \ A).card : ℝ) ≤ (n : ℝ) / 3 + 2 := by
      have h1 : ((Finset.Icc 1 n) \ A).card + A.card = n := by
        have := Finset.card_sdiff_add_card_eq_card hA
        simpa using this
      have hth_ge : (2 : ℝ) * (n : ℝ) / 3 - 2 ≤ (threshold n : ℝ) := by
        have h2 : n ≤ 2 * (n / 2) + 1 := by omega
        have h3 : n ≤ 3 * (n / 3) + 2 := by omega
        have h6 : 6 * (n / 6) ≤ n := Nat.mul_div_le n 6
        have h2r : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
        have h3r : (n : ℝ) ≤ 3 * ((n / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast h3
        have h6r : 6 * ((n / 6 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h6
        have hth : (threshold n : ℝ) = ((n / 2 : ℕ) : ℝ) + ((n / 3 : ℕ) : ℝ) - ((n / 6 : ℕ) : ℝ) := by
          unfold threshold
          have hsub : n / 6 ≤ n / 2 + n / 3 := by omega
          rw [Nat.cast_sub hsub, Nat.cast_add]
        linarith
      have h1r : (((Finset.Icc 1 n) \ A).card : ℝ) + (A.card : ℝ) = (n : ℝ) := by exact_mod_cast h1
      have hcAr : (threshold n : ℝ) < (A.card : ℝ) := by exact_mod_cast hcA
      linarith
    -- Lower bound on |S|: |S| ≥ (rho a - 1/3) * n - 2^ω(a) - 2
    have hS_lb : (S.card : ℝ) ≥ (rho a - 1 / 3 : ℝ) * (n : ℝ) - C_om * (n : ℝ) ^ (1 / 16 : ℝ) - 2 := by
      let Na := (Finset.Icc 1 n).filter fun x => Nat.Coprime x a
      have hNa_eq : Na.card = coprimeCount n a.primeFactors := (coprimeCount_eq_coprime_card n a ha_pos).symm
      have hNa_lb : (Na.card : ℝ) ≥ (n : ℝ) * rho a - (2 : ℝ) ^ a.primeFactors.card := by
        rw [hNa_eq]
        by_cases ha1 : a.primeFactors.Nonempty
        · have hleg := (abs_le.mp (coprimeCount_nat_legendre_le
            (fun p hp => Nat.prime_of_mem_primeFactors hp) ha1 n)).1
          rw [← rho_eq_prod ha_pos] at hleg
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at ha1
          rw [ha1, coprimeCount_empty, Finset.card_empty, pow_zero]
          have : rho a = 1 := by rw [rho_eq_prod ha_pos, ha1, Finset.prod_empty]
          rw [this]; linarith
      have hNa_sub : Na ⊆ S ∪ ((Finset.Icc 1 n) \ A) := by
        intro x hx
        simp only [Na, S, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff] at hx ⊢
        by_cases hxA : x ∈ A
        · left; exact ⟨hxA, hx.2.symm⟩
        · right; exact ⟨hx.1, hxA⟩
      have hnat : Na.card ≤ S.card + ((Finset.Icc 1 n) \ A).card :=
        (Finset.card_le_card hNa_sub).trans (Finset.card_union_le _ _)
      have hnr : (Na.card : ℝ) ≤ (S.card : ℝ) + (((Finset.Icc 1 n) \ A).card : ℝ) := by exact_mod_cast hnat
      have h2om := hom_le a ha_pos ha_le_n
      linarith
    -- Upper bound on |S_E|: |S_E| ≤ (n / 2) * rho a + 2^ω(a)
    have hSE_ub : (S_E.card : ℝ) ≤ ((n : ℝ) / 2) * rho a + C_om * (n : ℝ) ^ (1 / 16 : ℝ) := by
      let Na2 := (Finset.Icc 1 (n / 2)).filter fun k => Nat.Coprime k a
      have hSE_le_Na2 : S_E.card ≤ Na2.card := by
        refine Finset.card_le_card_of_injOn (· / 2) ?_ ?_
        · intro x hx
          rw [Finset.mem_coe] at hx ⊢
          simp only [S_E, S, Na2, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
          obtain ⟨⟨hxA, hcop⟩, h2x⟩ := hx
          have hxI := Finset.mem_Icc.mp (hA hxA)
          refine ⟨⟨Nat.div_pos (Nat.le_of_dvd hxI.1 h2x) (by norm_num), Nat.div_le_div_right hxI.2⟩, ?_⟩
          have hmul : 2 * (x / 2) = x := Nat.mul_div_cancel' h2x
          rw [← hmul] at hcop
          exact (Nat.coprime_mul_iff_right.mp hcop).2.symm
        · intro x₁ hx₁ x₂ hx₂ heq
          rw [Finset.mem_coe] at hx₁ hx₂
          dsimp at heq
          have h1 : 2 ∣ x₁ := (Finset.mem_filter.mp hx₁).2
          have h2 : 2 ∣ x₂ := (Finset.mem_filter.mp hx₂).2
          calc x₁ = 2 * (x₁ / 2) := (Nat.mul_div_cancel' h1).symm
            _ = 2 * (x₂ / 2) := by rw [heq]
            _ = x₂ := Nat.mul_div_cancel' h2
      have hNa2_eq : Na2.card = coprimeCount (n / 2) a.primeFactors :=
        (coprimeCount_eq_coprime_card (n / 2) a ha_pos).symm
      have hNa2_ub : (Na2.card : ℝ) ≤ ((n / 2 : ℕ) : ℝ) * rho a + (2 : ℝ) ^ a.primeFactors.card := by
        rw [hNa2_eq]
        by_cases ha1 : a.primeFactors.Nonempty
        · have hleg := (abs_le.mp (coprimeCount_nat_legendre_le
            (fun p hp => Nat.prime_of_mem_primeFactors hp) ha1 (n / 2))).2
          rw [← rho_eq_prod ha_pos] at hleg
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at ha1
          rw [ha1, coprimeCount_empty, Finset.card_empty, pow_zero]
          have : rho a = 1 := by rw [rho_eq_prod ha_pos, ha1, Finset.prod_empty]
          rw [this]; linarith
      have hfl : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := Nat.cast_div_le
      have h2om := hom_le a ha_pos ha_le_n
      have hSE_r : (S_E.card : ℝ) ≤ (Na2.card : ℝ) := by exact_mod_cast hSE_le_Na2
      nlinarith
    -- Lower bound on |S_O| = |S| - |S_E| ≥ (1/24) * n - 2 * C_om * n^(1/16) - 2
    have hSO_lb : (S_O.card : ℝ) ≥ (1 / 24 : ℝ) * (n : ℝ) - 2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ) - 2 := by
      have hpartS : S_E ∪ S_O = S := by
        ext x; simp only [S_E, S_O, Finset.mem_union, Finset.mem_filter, Nat.odd_iff]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro h; by_cases h2 : 2 ∣ x
          · left; exact ⟨h, h2⟩
          · right; exact ⟨h, by omega⟩
      have hdisjS : Disjoint S_E S_O := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have h1' := (Finset.mem_filter.mp h1).2
        have h2' := Nat.odd_iff.mp (Finset.mem_filter.mp h2).2
        omega
      have hcardS : S_E.card + S_O.card = S.card := by
        rw [← Finset.card_union_of_disjoint hdisjS, hpartS]
      have hcardSr : (S_E.card : ℝ) + (S_O.card : ℝ) = (S.card : ℝ) := by exact_mod_cast hcardS
      nlinarith
    -- Lower bound on |U|: |U| ≥ (1/200) * n
    have hU2_card : (1 / 200 : ℝ) * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) ≤ (U.card : ℝ) := by
      let BadOdd := (Finset.Icc 1 n).filter fun x => Odd x ∧ rho x ≤ (9 / 20 : ℝ)
      have hSO_sub : S_O ⊆ U ∪ ({1} : Finset ℕ) ∪ BadOdd := by
        intro y hy
        have hy' := Finset.mem_filter.mp hy
        have hyA : y ∈ A := (Finset.mem_filter.mp hy'.1).1
        have hyI : y ∈ Finset.Icc 1 n := hA hyA
        have hy1 : 1 ≤ y := (Finset.mem_Icc.mp hyI).1
        simp only [U, BadOdd, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
        by_cases hy_eq1 : y = 1
        · left; right; exact hy_eq1
        · by_cases hrho : (9 / 20 : ℝ) ≤ rho y
          · left; left; exact ⟨hy, by omega, hrho⟩
          · right; exact ⟨hyI, hy'.2, le_of_not_ge hrho⟩
      have hnat : S_O.card ≤ U.card + 1 + BadOdd.card := by
        calc S_O.card ≤ (U ∪ {1} ∪ BadOdd).card := Finset.card_le_card hSO_sub
          _ ≤ (U ∪ {1}).card + BadOdd.card := Finset.card_union_le _ _
          _ ≤ U.card + ({1} : Finset ℕ).card + BadOdd.card := by linarith [Finset.card_union_le U {1}]
          _ = U.card + 1 + BadOdd.card := by simp
      have hnr : (S_O.card : ℝ) ≤ (U.card : ℝ) + 1 + (BadOdd.card : ℝ) := by exact_mod_cast hnat
      have hbo := hodd_bound n
      have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow]; exact hrpow_le (by norm_num)
      have h16_le : (n : ℝ) ^ (1 / 16 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := hrpow_le (by norm_num)
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_zero (n : ℝ)]; exact hrpow_le (by norm_num)
      have herr_tot : 3 + 2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ) + E_odd * Real.sqrt (n : ℝ) ≤
          B_err * (n : ℝ) ^ (3 / 4 : ℝ) := by
        have ht1 : 2 * C_om * (n : ℝ) ^ (1 / 16 : ℝ) ≤ 2 * C_om * (n : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left h16_le (by positivity)
        have ht2 : E_odd * Real.sqrt (n : ℝ) ≤ E_odd * (n : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left hsqrt_le hE_odd
        have ht3 : (0 : ℝ) ≤ (E_C6 + 98 * C_om + 20 * C_om ^ 2 + 29997) * (n : ℝ) ^ (3 / 4 : ℝ) := by
          positivity
        dsimp [B_err]
        linarith
      have hn_rpow_le : (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) ≤ (n : ℝ) := by
        conv_rhs => rw [← Real.rpow_one (n : ℝ)]
        exact hrpow_le (by
          have : (0 : ℝ) ≤ 1 / (8 * (l : ℝ)) := by positivity
          linarith)
      -- 1/24 - 32/1000 - 1/1000 = 1/24 - 33/1000 = 26/3000 > 1/200 = 15/3000!
      linarith
    -- Lower bound on degree of every y ∈ U into V = S.erase a: ≥ (1/500) * n
    let d2 : ℕ := Nat.ceil ((1 / 500 : ℝ) * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))))
    have hd2_ge : (1 / 500 : ℝ) * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) ≤ (d2 : ℝ) := Nat.le_ceil _
    have hdeg2 : ∀ y ∈ U, d2 ≤ (V.filter fun z => Nat.Coprime y z).card := by
      intro y hy
      have hySO := (Finset.mem_filter.mp hy).1
      have hy_gt1 : 1 < y := (Finset.mem_filter.mp hy).2.1
      have hrho_y : (9 / 20 : ℝ) ≤ rho y := (Finset.mem_filter.mp hy).2.2
      have hyS := (Finset.mem_filter.mp hySO).1
      have hyA : y ∈ A := (Finset.mem_filter.mp hyS).1
      have hyI := Finset.mem_Icc.mp (hA hyA)
      have hy_pos : 0 < y := by omega
      have hy_le : y ≤ n := hyI.2
      let Nay := (Finset.Icc 1 n).filter fun z => Nat.Coprime z (a * y)
      have hNay_eq : Nay.card = coprimeCount n (a * y).primeFactors :=
        (coprimeCount_eq_coprime_card n (a * y) (Nat.mul_pos ha_pos hy_pos)).symm
      have hNay_lb : (Nay.card : ℝ) ≥ (n : ℝ) * rho a * rho y - (2 : ℝ) ^ (a * y).primeFactors.card := by
        rw [hNay_eq]
        have hrm := rho_mul_ge ha_pos hy_pos
        by_cases hne : (a * y).primeFactors.Nonempty
        · have hleg := (abs_le.mp (coprimeCount_nat_legendre_le
            (fun p hp => Nat.prime_of_mem_primeFactors hp) hne n)).1
          rw [← rho_eq_prod (Nat.mul_pos ha_pos hy_pos)] at hleg
          have hm1 : (n : ℝ) * (rho a * rho y) ≤ (n : ℝ) * rho (a * y) :=
            mul_le_mul_of_nonneg_left hrm hn_pos.le
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne, coprimeCount_empty, Finset.card_empty, pow_zero]
          have h1 : rho (a * y) = 1 := by
            rw [rho_eq_prod (Nat.mul_pos ha_pos hy_pos), hne, Finset.prod_empty]
          have h2 : rho a * rho y ≤ 1 := by
            have := rho_le_one a; have := rho_le_one y
            nlinarith [rho_pos ha_pos, rho_pos hy_pos]
          nlinarith
      have hNay_sub : Nay ⊆ (V.filter fun z => Nat.Coprime y z) ∪ ((Finset.Icc 1 n) \ A) ∪ {a} := by
        intro z hz
        simp only [Nay, V, S, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff,
          Finset.mem_erase, Finset.mem_singleton] at hz ⊢
        obtain ⟨hzI, hcop_zay⟩ := hz
        have hcop_za : Nat.Coprime z a := (Nat.coprime_mul_iff_right.mp hcop_zay).1
        have hcop_zy : Nat.Coprime z y := (Nat.coprime_mul_iff_right.mp hcop_zay).2
        by_cases hza : z = a
        · right; exact hza
        · by_cases hzA : z ∈ A
          · left; left; exact ⟨⟨hza, ⟨hzA, hcop_za.symm⟩⟩, hcop_zy.symm⟩
          · left; right; exact ⟨hzI, hzA⟩
      have hnat : Nay.card ≤ (V.filter fun z => Nat.Coprime y z).card + ((Finset.Icc 1 n) \ A).card + 1 := by
        calc Nay.card ≤ ((V.filter fun z => Nat.Coprime y z) ∪ ((Finset.Icc 1 n) \ A) ∪ {a}).card :=
              Finset.card_le_card hNay_sub
          _ ≤ ((V.filter fun z => Nat.Coprime y z) ∪ ((Finset.Icc 1 n) \ A)).card + ({a} : Finset ℕ).card :=
              Finset.card_union_le _ _
          _ ≤ (V.filter fun z => Nat.Coprime y z).card + ((Finset.Icc 1 n) \ A).card + 1 := by
              have := Finset.card_union_le (V.filter fun z => Nat.Coprime y z) ((Finset.Icc 1 n) \ A)
              simp; omega
      have hpf_ay : (a * y).primeFactors.card ≤ a.primeFactors.card + y.primeFactors.card := by
        rw [Nat.primeFactors_mul ha_pos.ne' hy_pos.ne']
        exact Finset.card_union_le _ _
      have h2ay : (2 : ℝ) ^ (a * y).primeFactors.card ≤ C_om ^ 2 * (n : ℝ) ^ (1 / 8 : ℝ) := by
        calc (2 : ℝ) ^ (a * y).primeFactors.card
            ≤ (2 : ℝ) ^ (a.primeFactors.card + y.primeFactors.card) :=
              pow_le_pow_right₀ (by norm_num) hpf_ay
          _ = (2 : ℝ) ^ a.primeFactors.card * (2 : ℝ) ^ y.primeFactors.card := pow_add _ _ _
          _ ≤ (C_om * (n : ℝ) ^ (1 / 16 : ℝ)) * (C_om * (n : ℝ) ^ (1 / 16 : ℝ)) :=
              mul_le_mul (hom_le a ha_pos ha_le_n) (hom_le y hy_pos hy_le) (by positivity) (by positivity)
          _ = C_om ^ 2 * ((n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ)) := by ring
          _ = C_om ^ 2 * (n : ℝ) ^ (1 / 8 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
      have h18_le : (n : ℝ) ^ (1 / 8 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := hrpow_le (by norm_num)
      have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
        rw [← Real.rpow_zero (n : ℝ)]; exact hrpow_le (by norm_num)
      have herr_tot : 3 + C_om ^ 2 * (n : ℝ) ^ (1 / 8 : ℝ) ≤ B_err * (n : ℝ) ^ (3 / 4 : ℝ) := by
        have ht1 : C_om ^ 2 * (n : ℝ) ^ (1 / 8 : ℝ) ≤ C_om ^ 2 * (n : ℝ) ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left h18_le (by positivity)
        have ht2 : (0 : ℝ) ≤ (E_C6 + E_odd + 100 * C_om + 19 * C_om ^ 2 + 29997) * (n : ℝ) ^ (3 / 4 : ℝ) := by
          positivity
        dsimp [B_err]
        linarith
      have hn_rpow_le : (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) ≤ (n : ℝ) := by
        conv_rhs => rw [← Real.rpow_one (n : ℝ)]
        exact hrpow_le (by
          have : (0 : ℝ) ≤ 1 / (8 * (l : ℝ)) := by positivity
          linarith)
      have hnr : (Nay.card : ℝ) ≤ ((V.filter fun z => Nat.Coprime y z).card : ℝ) +
          (((Finset.Icc 1 n) \ A).card : ℝ) + 1 := by exact_mod_cast hnat
      -- (3/4)*(9/20) - 1/3 - 1/1000 = 27/80 - 1/3 - 1/1000 = 1/240 - 1/1000 = 19/6000 > 1/500 = 12/6000!
      have hdeg_r : (1 / 500 : ℝ) * (n : ℝ) ^ (1 - 1 / (8 * (l : ℝ))) ≤
          ((V.filter fun z => Nat.Coprime y z).card : ℝ) := by
        have hprod_ge : (27 / 80 : ℝ) ≤ rho a * rho y := by
          have : (3 / 4 : ℝ) * (9 / 20 : ℝ) ≤ rho a * rho y :=
            mul_le_mul hcase hrho_y (by norm_num) hrho_a_pos.le
          linarith
        have hm1 : (27 / 80 : ℝ) * (n : ℝ) ≤ (n : ℝ) * rho a * rho y := by
          have := mul_le_mul_of_nonneg_left hprod_ge hn_pos.le
          linarith
        linarith
      exact Nat.ceil_le.mpr hdeg_r
    have hV2_le : V.card ≤ n := by
      have hV_sub_A : V ⊆ A := (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
      calc V.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card (hV_sub_A.trans hA)
        _ = n := by simp
    have hkst_apply := hK2 U.card V.card d2 hV2_le hU2_card hd2_ge
    obtain ⟨SU, TV, hSU_U, hTV_V, hSU_card, hTV_card, hUV⟩ :=
      exists_kll_of_min_deg Nat.Coprime U V l d2 hl hdeg2 hkst_apply
    have hU2_sub_S : U ⊆ S := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hV2_sub_S : V ⊆ S := Finset.erase_subset _ _
    have hS_sub_A : S ⊆ A := Finset.filter_subset _ _
    have ha_U : ∀ u ∈ SU, Nat.Coprime a u := fun u hu => (Finset.mem_filter.mp (hU2_sub_S (hSU_U hu))).2
    have ha_V : ∀ v ∈ TV, Nat.Coprime a v := fun v hv => (Finset.mem_filter.mp (hV2_sub_S (hTV_V hv))).2
    refine isContained_K1ll_of_sets ha_A (hSU_U.trans (hU2_sub_S.trans hS_sub_A))
      (hTV_V.trans (hV2_sub_S.trans hS_sub_A)) hSU_card hTV_card ?_ ?_ ?_ ha_U ha_V hUV
    · intro haSU
      have h1 : 1 < a := (Finset.mem_filter.mp (hSU_U haSU)).2.1
      have hcop : Nat.Coprime a a := ha_U a haSU
      have hgcd : a.gcd a = 1 := hcop.gcd_eq_one
      rw [Nat.gcd_self] at hgcd
      omega
    · intro haTV
      exact (Finset.mem_erase.mp (hTV_V haTV)).1 rfl
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hgt1 : 1 < x := (Finset.mem_filter.mp (hSU_U hx1)).2.1
      have hcop : Nat.Coprime x x := hUV x hx1 x hx2
      have hgcd : x.gcd x = 1 := hcop.gcd_eq_one
      rw [Nat.gcd_self] at hgcd
      omega

end Erdos883
