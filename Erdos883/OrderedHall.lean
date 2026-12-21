module

public import Erdos883.Defs
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Ordered Hall certificates for odd cycles in the coprime graph. -/

namespace Erdos883
open Finset SimpleGraph

variable {α β : Type*}

def H (c : ℕ) : ℕ := if c = 0 then 0 else c + 1

theorem H_mono : Monotone H := by
  intro a b hab
  simp only [H]
  split_ifs <;> omega

section Weights
variable [DecidableEq α] [LinearOrder β]

theorem discarded_tail_bound {Y₀ Y Ω : Finset α} (w : α → β) {b : ℕ}
    (h₀ : Y₀ ⊆ Y) (hY : Y ⊆ Ω) (hb : (Y \ Y₀).card = b)
    (htop : ∀ x ∈ Y \ Y₀, ∀ y ∈ Y₀, w x ≤ w y) (t : β) :
    (Y₀.filter (fun y => w y < t)).card ≤ (Ω.filter (fun x => w x < t)).card - b := by
  let low := Y₀.filter fun y => w y < t
  change low.card ≤ _
  by_cases hn : low.Nonempty
  · obtain ⟨z, hz⟩ := hn
    have hz' := mem_filter.mp hz
    have hd : Disjoint low (Y \ Y₀) := disjoint_left.mpr fun _ hx hy =>
      (mem_sdiff.mp hy).2 (mem_filter.mp hx).1
    have hs : low ∪ (Y \ Y₀) ⊆ Ω.filter (fun x => w x < t) := by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · exact mem_filter.mpr ⟨hY (h₀ (mem_filter.mp hx).1), (mem_filter.mp hx).2⟩
      · exact mem_filter.mpr ⟨hY (mem_sdiff.mp hx).1, (htop x hx z hz'.1).trans_lt hz'.2⟩
    have := card_le_card hs
    rw [card_union_of_disjoint hd, hb] at this
    omega
  · simp [not_nonempty_iff_eq_empty.mp hn]

theorem discarded_tail_bound_le {Y₀ Y Ω : Finset α} (w : α → β) {b : ℕ}
    (h₀ : Y₀ ⊆ Y) (hY : Y ⊆ Ω) (hb : (Y \ Y₀).card = b)
    (htop : ∀ x ∈ Y \ Y₀, ∀ y ∈ Y₀, w x ≤ w y) (t : β) :
    (Y₀.filter (fun y => w y < t)).card ≤ (Ω.filter (fun x => w x ≤ t)).card - b :=
  (discarded_tail_bound w h₀ hY hb htop t).trans
    (Nat.sub_le_sub_right (card_le_card fun _ h => mem_filter.mpr
      ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.le⟩) _)

end Weights

theorem ordered_gap_bound [LinearOrder β] {l : ℕ} (hl : 1 ≤ l)
    (o : Fin (l + 1) → α) (w : α → β)
    (hs : ∀ i j : Fin (l + 1), 1 ≤ i.val → j.val < l → i.val ≤ j.val → w (o j) ≤ w (o i))
    (t : β) :
    (univ.filter fun i : Fin l => w (o i.castSucc) < t ∨ w (o i.succ) < t).card ≤
      H ((univ.filter fun k : Fin (l + 1) => w (o k) < t).card) := by
  let low := univ.filter fun k : Fin (l + 1) => w (o k) < t
  let gaps := univ.filter fun i : Fin l => w (o i.castSucc) < t ∨ w (o i.succ) < t
  change gaps.card ≤ H low.card
  by_cases he : low = ∅
  · have hh (k : Fin (l + 1)) : ¬ w (o k) < t := fun h =>
      (notMem_empty k) (he ▸ (show k ∈ low by simpa [low] using h))
    simp [gaps, hh]
  let last : Fin l := ⟨l-1, by omega⟩
  let assign (i : Fin l) := if w (o i.succ) < t then i.succ else i.castSucc
  have hcase (i : Fin l) (hi : i ∈ gaps.erase last) (h : ¬ w (o i.succ) < t) : i.val = 0 := by
    obtain ⟨hne, hg⟩ := mem_erase.mp hi
    have hlt : i.val + 1 < l := by
      contrapose! hne
      apply Fin.ext
      dsimp [last]
      omega
    have hleft := (mem_filter.mp hg).2.resolve_right h
    by_contra! hpos
    exact h ((hs i.castSucc i.succ (by change 1 ≤ i.val; omega) hlt (by simp)).trans_lt hleft)
  have hcard : (gaps.erase last).card ≤ low.card := by
    apply card_le_card_of_injOn assign
    · intro i hi
      obtain ⟨_, hg⟩ := mem_erase.mp hi
      simp only [assign, low, SetLike.mem_coe, mem_filter, mem_univ, true_and]
      split_ifs with h
      · exact h
      · exact (mem_filter.mp hg).2.resolve_right h
    · intro i hi j hj hij
      apply Fin.ext
      have hv := congrArg Fin.val hij
      dsimp [assign] at hv
      split_ifs at hv with a b b <;> simp only [Fin.val_succ, Fin.val_castSucc] at hv
      all_goals first | omega | have := hcase i hi ‹_›; omega | have := hcase j hj ‹_›; omega
  have := pred_card_le_card_erase (s := gaps) (a := last)
  simpa [H, card_ne_zero.mpr (nonempty_iff_ne_empty.mpr he)] using
    (show gaps.card ≤ low.card + 1 by omega)

theorem ordered_hall {l : ℕ} (L : Fin l → Finset α)
    (h : ∀ j : Fin l, (univ.filter fun i => (L i).card ≤ j.val).card ≤ j.val) :
    ∃ u : Fin l → α, Function.Injective u ∧ ∀ i, u i ∈ L i := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' L).mp
  intro s
  by_contra! hlt
  have hsl : s.card ≤ l := by simpa using s.card_le_univ
  let j : Fin l := ⟨(s.biUnion L).card, by omega⟩
  have hs : s ⊆ univ.filter fun i => (L i).card ≤ j.val := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, card_le_card (subset_biUnion_of_mem L hi)⟩
  exact hlt.not_ge ((card_le_card hs).trans (h j))

theorem odd_cycle_of_skeleton_connectors (G : SimpleGraph α) {l : ℕ} (hl : 1 ≤ l)
    (o : Fin (l + 1) → α) (u : Fin l → α) (ho : Function.Injective o)
    (hu : Function.Injective u) (close : G.Adj (o (Fin.last l)) (o 0))
    (step : ∀ i : Fin l, G.Adj (o i.castSucc) (u i) ∧ G.Adj (u i) (o i.succ))
    (avoid : ∀ i k, u i ≠ o k) : 2 * l + 1 ∈ G.oddCycleLengths := by
  have path (k : ℕ) (hk : k ≤ l) : ∃ p : G.Walk (o ⟨k, by omega⟩) (o 0),
      p.IsPath ∧ p.length = 2*k ∧ ∀ x ∈ p.support,
        (∃ i : Fin (l+1), i.val ≤ k ∧ x = o i) ∨ (∃ i : Fin l, i.val < k ∧ x = u i) := by
    induction k with
    | zero =>
      refine ⟨.nil, .nil, rfl, ?_⟩
      intro x hx
      exact Or.inl ⟨0, le_rfl, by simpa using hx⟩
    | succ k ih =>
      obtain ⟨p, hp, plen, mem⟩ := ih (by omega)
      let i : Fin l := ⟨k, by omega⟩
      have h₁ : u i ∉ p.support := by
        intro hx
        rcases mem _ hx with ⟨j, _, eq⟩ | ⟨j, hj, eq⟩
        · exact avoid i j eq
        · exact (Nat.ne_of_lt hj) (congrArg Fin.val (hu eq).symm)
      have h₂ : o i.succ ∉ p.support := by
        intro hx
        rcases mem _ hx with ⟨j, hj, eq⟩ | ⟨j, _, eq⟩
        · have hv := congrArg Fin.val (ho eq)
          change k + 1 = j.val at hv
          omega
        · exact avoid j i.succ eq.symm
      refine ⟨.cons (step i).2.symm (.cons (step i).1.symm p), ?_, by simp [plen]; omega, ?_⟩
      · apply (hp.cons h₁).cons
        exact fun hx => (List.mem_cons.mp hx).elim (avoid i i.succ).symm h₂
      · intro x hx
        simp only [Walk.support_cons, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact Or.inl ⟨i.succ, le_rfl, rfl⟩
        · exact Or.inr ⟨i, Nat.lt_succ_self k, rfl⟩
        · rcases mem x hx with ⟨j, hj, eq⟩ | ⟨j, hj, eq⟩
          · exact Or.inl ⟨j, by omega, eq⟩
          · exact Or.inr ⟨j, by omega, eq⟩
  obtain ⟨p,hp,plen,_⟩ := path l le_rfl
  refine ⟨⟨o 0, .cons close.symm p, Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by simpa using hp, by simp [plen]; omega⟩, by simp [plen]⟩, l, rfl⟩

def odds (n : ℕ) : Finset ℕ := (Icc 1 n).filter Odd

theorem exists_coprime_pair_odd {n : ℕ} (hn : 3 ≤ n) {Y₀ : Finset ℕ}
    (hs : Y₀ ⊆ odds n) (hc : n/3 - n/6 + 1 ≤ Y₀.card) :
    ∃ a ∈ Y₀, ∃ a' ∈ Y₀, a ≠ a' ∧ Nat.Coprime a a' := by
  let group (v : ℕ) := (v-3)/6
  have hm : Set.MapsTo group Y₀ (range (n/3-n/6)) := by
    intro v hv
    have ⟨hv', ho⟩ := mem_filter.mp (hs hv)
    obtain ⟨k,hk⟩ := ho
    have := (mem_Icc.mp hv').2
    apply mem_range.mpr
    dsimp [group]
    omega
  obtain ⟨a, ha, b, hb, hne, he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by simpa using (show n/3-n/6 < Y₀.card by omega)) hm
  refine ⟨a, ha, b, hb, hne, ?_⟩
  have near {x y : ℕ} (hx : Odd x) (hy : Odd y) (hlt : x < y)
      (hg : group x = group y) : Nat.Coprime x y := by
    by_cases h : x = 1
    · simp [h]
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    dsimp [group] at hg
    have htwo : Nat.Coprime x 2 := Nat.coprime_two_right.mpr ⟨i,hi⟩
    rcases (show y = x+2 ∨ y = x+4 by omega) with rfl | rfl
    · exact Nat.coprime_self_add_right.mpr htwo
    · exact Nat.coprime_self_add_right.mpr (htwo.pow_right 2)
  have oa := (mem_filter.mp (hs ha)).2
  have ob := (mem_filter.mp (hs hb)).2
  rcases lt_or_gt_of_ne hne with h | h
  · exact near oa ob h he
  · exact (near ob oa h he.symm).symm

theorem exists_subset_threshold_add_one {n : ℕ} {A : Finset ℕ} (_hA : A ⊆ Icc 1 n)
    (hc : threshold n < A.card) :
    ∃ B ⊆ A, B.card = threshold n + 1 ∧
      (coprimeGraph.induce (B : Set ℕ)).oddCycleLengths ⊆
        (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  obtain ⟨B,hB,hcB⟩ := exists_subset_card_eq hc
  refine ⟨B,hB,hcB,?_⟩
  rintro k ⟨⟨v,p,hp,hk⟩,ho⟩
  let e := coprimeGraph.induceHomOfLE (show (B : Set ℕ) ⊆ A from hB)
  exact ⟨⟨e v,p.map e.toHom,hp.map e.injective, by simpa using hk⟩,ho⟩

/-- Enumerate a finite set in decreasing weight, with ties in arbitrary order. -/
private theorem sorted_enum [LinearOrder β] (s : Finset α) (w : α → β) :
    ∃ e : Fin s.card ≃ s, Antitone (fun i => w (e i)) := by
  classical
  let f := s.equivFin.symm
  let v (i : Fin s.card) := OrderDual.toDual (w (f i))
  exact ⟨(Tuple.sort v).trans f, Tuple.monotone_sort v⟩

private theorem retain_top [DecidableEq α] [LinearOrder β] (Y : Finset α)
    (w : α → β) {k : ℕ} (hk : k ≤ Y.card) :
    ∃ R ⊆ Y, R.card = k ∧ ∀ x ∈ Y \ R, ∀ y ∈ R, w x ≤ w y := by
  obtain ⟨e,he⟩ := sorted_enum Y w
  let f (i : Fin k) : α := e (i.castLE hk)
  refine ⟨univ.image f, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact (e _).property
  · rw [card_image_of_injective, card_univ, Fintype.card_fin]
    exact Subtype.val_injective.comp (e.injective.comp (Fin.castLE_injective hk))
  · intro x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    let j := e.symm ⟨x,(mem_sdiff.mp hx).1⟩
    have hj : k ≤ j.val := by
      by_contra! h
      apply (mem_sdiff.mp hx).2
      refine mem_image.mpr ⟨⟨j,h⟩,mem_univ _,?_⟩
      change ((e j : Y) : α) = x
      simp [j]
    have h := he (show i.castLE hk ≤ j by change i.val ≤ j.val; omega)
    simpa [f,j] using h

private theorem ordered_skeleton [DecidableEq α] [LinearOrder β] {R : Finset α}
    (w : α → β) {l : ℕ} (hl : 1 ≤ l) (hc : l+1 ≤ R.card)
    {a b : α} (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b) :
    ∃ o : Fin (l+1) → α, Function.Injective o ∧ (∀ i, o i ∈ R) ∧
      o 0 = a ∧ o (Fin.last l) = b ∧
      ∀ i j : Fin (l+1), 1 ≤ i.val → j.val < l → i.val ≤ j.val → w (o j) ≤ w (o i) := by
  let s := (R.erase a).erase b
  have hc' : s.card = R.card - 2 := by
    simp [s,card_erase_of_mem,ha,hb,hab.symm,Nat.sub_sub]
  obtain ⟨e,he⟩ := sorted_enum s w
  let o (i : Fin (l+1)) : α := if h₀ : i.val = 0 then a else if h : i.val = l then b
    else e ⟨i.val-1, by omega⟩
  have hm (i : Fin s.card) := mem_erase.mp (e i).property
  have hm' (i : Fin s.card) := mem_erase.mp (hm i).2
  refine ⟨o, ?_, ?_, by simp [o], by simp [o, show l ≠ 0 by omega], ?_⟩
  · intro i j eq
    apply Fin.ext
    dsimp [o] at eq
    split_ifs at eq <;> first
      | omega | exact (hab eq).elim | exact (hab eq.symm).elim
      | exact ((hm _).1 eq).elim | exact ((hm _).1 eq.symm).elim
      | exact ((hm' _).1 eq).elim | exact ((hm' _).1 eq.symm).elim
      | have hv := congrArg Fin.val (e.injective (Subtype.ext eq)); dsimp at hv; omega
  · intro i
    dsimp [o]
    split_ifs <;> first | exact ha | exact hb | exact (hm' _).2
  · intro i j hi hj hij
    dsimp [o]
    split_ifs <;> first | omega | exact he (by change i.val-1 ≤ j.val-1; omega)

/-- Common neighbors in the designated pool, after removing the skeleton. -/
noncomputable def connectorList (G : SimpleGraph α) (P S : Finset α) (x y : α) : Finset α := by
  classical
  exact (P.filter fun z => G.Adj x z ∧ G.Adj z y) \ S

private theorem mem_connectorList {G : SimpleGraph α} {P S : Finset α} {x y z : α} :
    z ∈ connectorList G P S x y ↔ z ∈ P ∧ G.Adj x z ∧ G.Adj z y ∧ z ∉ S := by
  classical
  simp [connectorList,and_assoc]

private theorem weighted_representatives [DecidableEq α] [LinearOrder β]
    {l b : ℕ} (hl : 1 ≤ l) {R Y Ω : Finset α} (w : α → β)
    (hR : R ⊆ Y) (hY : Y ⊆ Ω) (hb : (Y \ R).card = b)
    (htop : ∀ x ∈ Y \ R, ∀ y ∈ R, w x ≤ w y)
    (o : Fin (l+1) → α) (hi : Function.Injective o) (hm : ∀ i, o i ∈ R)
    (hs : ∀ i j : Fin (l+1), 1 ≤ i.val → j.val < l → i.val ≤ j.val → w (o j) ≤ w (o i))
    (L : Fin l → Finset α) (h : ∀ j : Fin l, ∃ t : β,
      H ((Ω.filter (fun x => w x < t)).card - b) ≤ j.val ∧
      ∀ i : Fin l, t ≤ w (o i.castSucc) → t ≤ w (o i.succ) → j.val < (L i).card) :
    ∃ u : Fin l → α, Function.Injective u ∧ ∀ i, u i ∈ L i := by
  apply ordered_hall
  intro j
  obtain ⟨t, hcount, hgood⟩ := h j
  refine (card_le_card ?_).trans ((ordered_gap_bound hl o w hs t).trans
    ((H_mono ((card_le_card_of_injOn o ?_ hi.injOn).trans
      (discarded_tail_bound w hR hY hb htop t))).trans hcount))
  · intro i hi'
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    by_contra! h'
    exact (mem_filter.mp hi').2.not_gt (hgood i h'.1 h'.2)
  · intro i hi'
    exact mem_filter.mpr ⟨hm i,(mem_filter.mp hi').2⟩

section Certificate
variable [DecidableEq α] [LinearOrder β]
    (G : SimpleGraph α) {l b : ℕ} (hl : 1 ≤ l) {R Y Ω : Finset α}
    (w : α → β) (hR : R ⊆ Y) (hY : Y ⊆ Ω) (hb : (Y \ R).card = b)
    (htop : ∀ x ∈ Y \ R, ∀ y ∈ R, w x ≤ w y) (hc : l+1 ≤ R.card)
    {a a' : α} (ha : a ∈ R) (ha' : a' ∈ R) (hadj : G.Adj a a')
    (P : Finset α)
    (cert : ∀ S ⊆ R, S.card = l+1 → ∀ j : Fin l, ∃ t : β,
      H ((Ω.filter (fun x => w x < t)).card - b) ≤ j.val ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → t ≤ w x → t ≤ w y → j.val < (connectorList G P S x y).card)

include hl hR hY hb htop hc ha ha' hadj cert in
theorem weighted_connector_certificate_induce {V : Set α} (hrV : (R : Set α) ⊆ V)
    (hpV : (P : Set α) ⊆ V) : 2*l+1 ∈ (G.induce V).oddCycleLengths := by
  obtain ⟨o,hi,hm,ho,hlast,hs⟩ := ordered_skeleton w hl hc ha ha' hadj.ne
  let S := univ.image o
  have hmem (i) : o i ∈ S := mem_image_of_mem _ (mem_univ i)
  have hsub : S ⊆ R := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact hm i
  have hcard : S.card = l+1 := by simp [S,card_image_of_injective _ hi]
  let L (i : Fin l) := connectorList G P S (o i.castSucc) (o i.succ)
  obtain ⟨u,hu,hum⟩ := weighted_representatives hl w hR hY hb htop o hi hm hs L (by
    intro j
    obtain ⟨t, ht, hg⟩ := cert S hsub hcard j
    exact ⟨t,ht,fun i => hg _ (hmem _) _ (hmem _)
      (hi.ne (by intro eq; have := congrArg Fin.val eq; simp at this))⟩)
  classical
  have info (i : Fin l) : u i ∈ P ∧ G.Adj (o i.castSucc) (u i) ∧
      G.Adj (u i) (o i.succ) ∧ u i ∉ S := by
    simpa [L,connectorList,and_assoc] using hum i
  apply odd_cycle_of_skeleton_connectors (G.induce V) hl
    (fun i => ⟨o i,hrV (hm i)⟩) (fun i => ⟨u i,hpV (info i).1⟩)
    (fun _ _ h => hi (congrArg Subtype.val h)) (fun _ _ h => hu (congrArg Subtype.val h))
  · change G.Adj (o (Fin.last l)) (o 0)
    simpa [hlast,ho] using hadj.symm
  · exact fun i => ⟨(info i).2.1,(info i).2.2.1⟩
  · intro i k heq
    have eq : u i = o k := congrArg Subtype.val heq
    exact (info i).2.2.2 (eq ▸ hmem k)

include hl hR hY hb htop hc ha ha' hadj cert in
theorem weighted_connector_certificate : 2*l+1 ∈ G.oddCycleLengths := by
  obtain ⟨⟨v,p,hp,hk⟩,hodd⟩ := weighted_connector_certificate_induce
    G hl w hR hY hb htop hc ha ha' hadj P cert (Set.subset_univ _) (Set.subset_univ _)
  let e := SimpleGraph.Embedding.induce (G := G) (Set.univ : Set α)
  exact ⟨⟨e v,p.map e.toHom,hp.map e.injective,by simpa using hk⟩,hodd⟩

end Certificate

/-- Even vertices are indexed by their halves. -/
def evens (n : ℕ) : Finset ℕ := (Icc 1 (n/2)).image (2 * ·)

def missingEvens (n : ℕ) (A : Finset ℕ) : ℕ := (evens n \ A).card

def pairPool (q x y : ℕ) : Finset ℕ := (Icc 1 q).filter fun z => Nat.Coprime z (x*y)

private theorem even_iff {n x : ℕ} : x ∈ evens n ↔ x ∈ Icc 1 n ∧ ¬ Odd x := by
  simp only [evens,mem_image,mem_Icc,Odd]
  constructor
  · rintro ⟨k,⟨hk,hn⟩,rfl⟩
    exact ⟨⟨by omega,by omega⟩,by rintro ⟨j,hj⟩; omega⟩
  · rintro ⟨⟨hx,hn⟩,ho⟩
    have hmod : x % 2 = 0 := by
      by_contra! h
      exact ho ⟨x/2, by omega⟩
    exact ⟨x/2,⟨by omega,by omega⟩,by omega⟩

private theorem odd_count {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
    (hc : A.card = threshold n + 1) :
    (A ∩ odds n).card = n/3-n/6+1+missingEvens n A := by
  have he : (evens n).card = n/2 := by
    simp [evens,card_image_of_injective _ (show Function.Injective (2*· : ℕ → ℕ) by
      intro i j h; change 2*i = 2*j at h; omega)]
  have heq : A \ evens n = A ∩ odds n := by
    ext x
    simp only [mem_sdiff,mem_inter,odds,mem_filter,even_iff]
    by_cases h : x ∈ A <;> simp [h,show x ∈ A → x ∈ Icc 1 n from fun hx => hA hx]
  have h₁ := card_sdiff_add_card_inter A (evens n)
  have h₂ := card_sdiff_add_card_inter (evens n) A
  rw [inter_comm, he] at h₂
  rw [heq] at h₁
  unfold missingEvens threshold at *
  omega

private theorem coprime_adj {x y : ℕ} (hne : x ≠ y) (h : Nat.Coprime x y) :
    coprimeGraph.Adj x y := ⟨hne,Or.inl h⟩

private theorem coprime_certificate [LinearOrder β] {n l : ℕ} (hn : 6 ≤ n)
    (hl : 1 ≤ l) (hlm : l ≤ n/6) {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
    (hc : A.card = threshold n + 1) (w : ℕ → β) (P : Finset ℕ) (hp : P ⊆ A)
    (cert : ∀ S ⊆ A ∩ odds n, S.card = l+1 → ∀ j : Fin l, ∃ t : β,
      H (((odds n).filter (fun x => w x < t)).card - missingEvens n A) ≤ j.val ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → t ≤ w x → t ≤ w y →
        j.val < (connectorList coprimeGraph P S x y).card) :
    2*l+1 ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  have hY := odd_count hA hc
  obtain ⟨R,hR,hr,htop⟩ := retain_top (A ∩ odds n) w (k := n/3-n/6+1) (by omega)
  have hRO : R ⊆ odds n := hR.trans inter_subset_right
  obtain ⟨a,ha,a',ha',hne,hcp⟩ := exists_coprime_pair_odd (by omega) hRO hr.ge
  apply weighted_connector_certificate_induce coprimeGraph hl w hR inter_subset_right
    (by have := card_sdiff_add_card_eq_card hR; omega) htop (by omega)
    ha ha' (coprime_adj hne hcp) P (fun S hS => cert S (hS.trans hR))
    (hR.trans inter_subset_left) hp

private theorem count_after_deletions {pool unavailable lists : Finset ℕ} {j : ℕ}
    (h : unavailable.card + j < pool.card) (hs : pool \ unavailable ⊆ lists) :
    j < lists.card := by
  have := card_le_card_sdiff_add_card (s := pool) (t := unavailable)
  have := card_le_card hs
  omega

/-- Sufficient weighted Hall bounds using just the even connectors in A. -/
theorem even_connector_certificate [LinearOrder β] {n l : ℕ} (hn : 6 ≤ n)
    (hl : 1 ≤ l) (hlm : l ≤ n/6) {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
    (hc : A.card = threshold n + 1) (w : ℕ → β)
    (cert : ∀ j : Fin l, ∃ t : β,
      H (((odds n).filter (fun x => w x < t)).card - missingEvens n A) ≤ j.val ∧
      ∀ x ∈ odds n, ∀ y ∈ odds n, x ≠ y → t ≤ w x → t ≤ w y →
        missingEvens n A + j.val < (pairPool (n/2) x y).card) :
    2*l+1 ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  apply coprime_certificate hn hl hlm hA hc w (A ∩ evens n) inter_subset_left
  intro S hS _ j
  obtain ⟨t,ht,hg⟩ := cert j
  refine ⟨t,ht,?_⟩
  intro x hx y hy hne hxw hyw
  have ho {v} (h : v ∈ S) : v ∈ odds n := (mem_inter.mp (hS h)).2
  have count := hg x (ho hx) y (ho hy) hne hxw hyw
  let pool := (pairPool (n/2) x y).image (2*·)
  apply count_after_deletions (pool := pool) (unavailable := evens n \ A)
  · simpa [pool,card_image_of_injective _ (show Function.Injective (2*· : ℕ → ℕ) by
      intro i j h; change 2*i = 2*j at h; omega),missingEvens] using count
  · intro z hz
    obtain ⟨hz,ha⟩ := mem_sdiff.mp hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hz
    obtain ⟨hk,hcp⟩ := mem_filter.mp hk
    have hev : 2*k ∈ evens n := mem_image_of_mem _ hk
    have hnS : 2*k ∉ S := fun hs => (even_iff.mp hev).2 (mem_filter.mp (ho hs)).2
    have hcp' := Nat.coprime_mul_iff_right.mp hcp
    have x2 := (mem_filter.mp (ho hx)).2.coprime_two_right
    have y2 := (mem_filter.mp (ho hy)).2.coprime_two_right
    apply mem_connectorList.mpr
    refine ⟨mem_inter.mpr ⟨?_,hev⟩,?_,?_,hnS⟩
    · by_contra h
      exact ha (mem_sdiff.mpr ⟨hev,h⟩)
    · exact coprime_adj (fun e => hnS (e ▸ hx)) (Nat.coprime_mul_iff_right.mpr ⟨x2,hcp'.1.symm⟩)
    · exact (coprime_adj (x := y) (y := 2*k) (fun e => hnS (e ▸ hy))
        (Nat.coprime_mul_iff_right.mpr ⟨y2,hcp'.2.symm⟩)).symm

/-- Sufficient weighted Hall bounds using all available connectors outside the skeleton. -/
theorem all_connector_certificate [LinearOrder β] {n l : ℕ} (hn : 6 ≤ n)
    (hl : 1 ≤ l) (hlm : l ≤ n/6) {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
    (hc : A.card = threshold n + 1) (w : ℕ → β)
    (cert : ∀ j : Fin l, ∃ t : β,
      H (((odds n).filter (fun x => w x < t)).card - missingEvens n A) ≤ j.val ∧
      ∀ x ∈ odds n, ∀ y ∈ odds n, x ≠ y → t ≤ w x → t ≤ w y →
        n - threshold n + l + j.val < (pairPool n x y).card) :
    2*l+1 ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  apply coprime_certificate hn hl hlm hA hc w A Subset.rfl
  intro S hS hs j
  obtain ⟨t,ht,hg⟩ := cert j
  refine ⟨t,ht,?_⟩
  intro x hx y hy hne hxw hyw

  have ho {v} (h : v ∈ S) : v ∈ odds n := (mem_inter.mp (hS h)).2
  apply count_after_deletions (pool := pairPool n x y) (unavailable := (Icc 1 n \ A) ∪ S)
  · have := card_union_le (Icc 1 n \ A) S
    have hsize := card_sdiff_add_card_eq_card hA
    simp only [Nat.card_Icc, Nat.add_one_sub_one] at hsize
    have := hg x (ho hx) y (ho hy) hne hxw hyw
    omega
  · intro z hz
    obtain ⟨hz,hu⟩ := mem_sdiff.mp hz
    obtain ⟨hz,hcp⟩ := mem_filter.mp hz
    have hnS : z ∉ S := fun h => hu (mem_union_right _ h)
    have hcp' := Nat.coprime_mul_iff_right.mp hcp
    apply mem_connectorList.mpr
    refine ⟨?_,coprime_adj (fun e => hnS (e ▸ hx)) hcp'.1.symm,
      (coprime_adj (x := y) (y := z) (fun e => hnS (e ▸ hy)) hcp'.2.symm).symm,hnS⟩
    by_contra h
    exact hu (mem_union_left _ (mem_sdiff.mpr ⟨hz,h⟩))

/-- The budget is the number of unavailable connectors before choosing representatives.
Smaller numerical ranks are better. The cutoff may vary with the list-size test. -/
def rankHall (n l b budget : ℕ) (rank M : ℕ → ℕ) : Prop :=
  ∀ j : Fin l, ∃ r, H (((odds n).filter (fun x => r < rank x)).card - b) ≤ j.val ∧
    budget + j.val < M r

def rankPairBound (n q : ℕ) (rank M : ℕ → ℕ) : Prop :=
  ∀ x ∈ odds n, ∀ y ∈ odds n, x ≠ y → ∀ r, rank x ≤ r → rank y ≤ r →
    M r ≤ (pairPool q x y).card

theorem odd_cycle_of_exact_rank {n l : ℕ} (hn : 6 ≤ n) (hl : 1 ≤ l) (hlm : l ≤ n/6)
    (rank M_even M_all : ℕ → ℕ) (he : rankPairBound n (n/2) rank M_even)
    (ha : rankPairBound n n rank M_all)
    (cert : ∀ b ≤ (odds n).card - (n/3-n/6) - 1,
      rankHall n l b b rank M_even ∨ rankHall n l b (n-threshold n+l) rank M_all)
    {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (hc : threshold n < A.card) :
    2*l+1 ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  obtain ⟨B,hB,hcB,lift⟩ := exists_subset_threshold_add_one hA hc
  apply lift
  have hI := hB.trans hA
  have hY := odd_count hI hcB
  have hmax := card_le_card (inter_subset_right (s₁ := B) (s₂ := odds n))
  let w (x : ℕ) := OrderDual.toDual (rank x)
  rcases cert (missingEvens n B) (by omega) with even | all
  · apply even_connector_certificate hn hl hlm hI hcB w
    intro j
    obtain ⟨r,ht,hm⟩ := even j
    exact ⟨OrderDual.toDual r,ht,fun x hx y hy ne wx wy => hm.trans_le (he x hx y hy ne r wx wy)⟩
  · apply all_connector_certificate hn hl hlm hI hcB w
    intro j
    obtain ⟨r,ht,hm⟩ := all j
    exact ⟨OrderDual.toDual r,ht,fun x hx y hy ne wx wy => hm.trans_le (ha x hx y hy ne r wx wy)⟩

/-- The non-strict ambient count for arbitrary connectors (independent of the chosen A). -/
noncomputable def N_A (n : ℕ) (w : ℕ → ℝ) (t : ℝ) : ℕ :=
  ((odds n).filter (fun x => w x ≤ t)).card

noncomputable def cutoff (q y : ℕ) := Real.sqrt ((y : ℝ) / (q : ℝ))

noncomputable def Ntilde (n : ℕ) (w : ℕ → ℝ) (y : ℕ) : ℕ :=
  N_A n w (cutoff (n/2) y)

/-- First failure of the even count. The infimum is infinite if arbitrary input weights
give no failure at any positive index. -/
noncomputable def y1 (n : ℕ) (w : ℕ → ℝ) : ℕ∞ :=
  if 0 < Ntilde n w 0 then 0 else
    sInf ((fun y : ℕ => (y : ℕ∞)) '' {y : ℕ | 1 ≤ y ∧ y ≤ Ntilde n w y})

noncomputable def allThreshold (n l j : ℕ) : ℝ := cutoff n (n-threshold n+l+j-1)

noncomputable def b_A (n : ℕ) (w : ℕ → ℝ) : ℕ :=
  max (N_A n w (allThreshold n (n/6) 1))
    ((Icc 2 (n/6)).sup fun j => N_A n w (allThreshold n (n/6) j) - (j-2))

def weightPairBound (n q : ℕ) (w : ℕ → ℝ) : Prop :=
  ∀ x ∈ odds n, ∀ y ∈ odds n, x ≠ y → ∀ t : ℝ, 0 ≤ t → t ≤ w x → t ≤ w y →
    (q : ℝ)*t^2 < ((pairPool q x y).card : ℝ)

private theorem pair_at_cutoff {n q : ℕ} {w : ℕ → ℝ} (h : weightPairBound n q w)
    (hq : 0 < q) (d : ℕ) {x y : ℕ} (hx : x ∈ odds n) (hy : y ∈ odds n)
    (hne : x ≠ y) (hwx : cutoff q d ≤ w x) (hwy : cutoff q d ≤ w y) :
    d < (pairPool q x y).card := by
  have hh := h x hx y hy hne (cutoff q d) (Real.sqrt_nonneg _) hwx hwy
  have heq : (q : ℝ) * (cutoff q d)^2 = d := by
    rw [cutoff,Real.sq_sqrt (by positivity)]
    field_simp
  rw [heq] at hh
  exact_mod_cast hh

private theorem strict_count_le {n : ℕ} {w : ℕ → ℝ} {s t : ℝ} (h : s ≤ t) :
    ((odds n).filter (fun x => w x < s)).card ≤ N_A n w t :=
  card_le_card fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.le.trans h⟩

private theorem below_first_failure {n y : ℕ} {w : ℕ → ℝ} (hz : Ntilde n w 0 = 0)
    (hy : 1 ≤ y) (hlt : (y : ℕ∞) < y1 n w) : Ntilde n w y < y := by
  by_contra! h
  simp only [y1,hz,lt_self_iff_false,if_false] at hlt
  exact hlt.not_ge (sInf_le ⟨y,⟨hy,h⟩,rfl⟩)

private theorem all_threshold_mono {n l m j : ℕ} (hm : l ≤ m) :
    allThreshold n l j ≤ allThreshold n m j := by
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact_mod_cast (show n-threshold n+l+j-1 ≤ n-threshold n+m+j-1 by omega)

theorem odd_cycle_of_G_GA_overlap {n : ℕ} (hn : 6 ≤ n) (w_q w_n : ℕ → ℝ)
    (he : weightPairBound n (n/2) w_q) (ha : weightPairBound n n w_n)
    (hzero : Ntilde n w_q 0 = 0) (hover : (b_A n w_n : ℕ∞) ≤ y1 n w_q - ↑(n/6))
    {A : Finset ℕ} (hA : A ⊆ Icc 1 n) (hc : threshold n < A.card)
    {L : ℕ} (hodd : Odd L) (hlo : 3 ≤ L) (hhi : L ≤ n/3+1) :
    L ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  obtain ⟨l,rfl⟩ := hodd
  have hl : 1 ≤ l := by omega
  have hlm : l ≤ n/6 := by omega
  obtain ⟨B,hB,hcB,lift⟩ := exists_subset_threshold_add_one hA hc
  apply lift
  let b := missingEvens n B
  by_cases hg : b < b_A n w_n
  · apply even_connector_certificate hn hl hlm (hB.trans hA) hcB w_q
    intro j
    let d := b+j.val
    refine ⟨cutoff (n/2) d,?_,fun _ hx _ hy ne => pair_at_cutoff he (by omega) d hx hy ne⟩
    have hlt : (d : ℕ∞) < y1 n w_q := by
      cases hy : y1 n w_q using ENat.recTopCoe with
      | top => simp
      | coe k =>
        rw [hy,← ENat.natCast_sub] at hover
        have hv : b_A n w_n ≤ k-n/6 := by exact_mod_cast hover
        exact_mod_cast (show d < k by dsimp [d]; omega)
    have hcount := strict_count_le (n := n) (w := w_q) (le_refl (cutoff (n/2) d))
    change _ ≤ Ntilde n w_q d at hcount
    apply (H_mono (Nat.sub_le_sub_right hcount b)).trans
    change H (Ntilde n w_q d - b) ≤ j.val
    by_cases hd : d = 0
    · simp [hd,hzero,H]
    · have hsmall := below_first_failure hzero (by omega : 1 ≤ d) hlt
      have hd' : d = b + j.val := rfl
      unfold H
      split_ifs <;> omega
  · apply all_connector_certificate hn hl hlm (hB.trans hA) hcB w_n
    intro j
    let t := allThreshold n l (j.val+1)
    have ht : t = cutoff n (n-threshold n+l+j.val) := by
      unfold t allThreshold
      congr 1
    refine ⟨t,?_,?_⟩
    · have hcount := strict_count_le (n := n) (w := w_n)
        (all_threshold_mono (n := n) (j := j.val+1) hlm)
      apply (H_mono (Nat.sub_le_sub_right hcount b)).trans
      by_cases hj : j.val = 0
      · have hb := le_max_left (N_A n w_n (allThreshold n (n/6) 1))
            ((Icc 2 (n/6)).sup fun j => N_A n w_n (allThreshold n (n/6) j) - (j-2))
        change _ ≤ b_A n w_n at hb
        simp [hj,H,Nat.sub_eq_zero_of_le (hb.trans (Nat.le_of_not_gt hg))]
      · have hjmem : j.val+1 ∈ Icc 2 (n/6) := mem_Icc.mpr ⟨by omega,by omega⟩
        have hb : N_A n w_n (allThreshold n (n/6) (j.val+1)) - (j.val+1-2) ≤ b_A n w_n :=
          (Finset.le_sup (f := fun k => N_A n w_n (allThreshold n (n/6) k) - (k-2)) hjmem).trans
            (le_max_right _ _)
        unfold H
        split_ifs <;> omega
    · rw [ht]
      exact fun _ hx _ hy ne => pair_at_cutoff ha (by omega) _ hx hy ne

end Erdos883
