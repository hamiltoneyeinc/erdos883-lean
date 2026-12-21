module

public import Erdos883.AnalyticTailEuler

@[expose] public section

/-! Separate odd integers by their exact pattern of prime divisors in Q5.
In the moment expansion, the empty set and the singleton {17} use the period
discrepancy. The remaining terms use the count of positive multiples. -/

namespace Erdos883.AnalyticTail
open Finset

def pattern (v : ℕ) := Q5 ∩ v.primeFactors
def tot (S : Finset ℕ) := ∏ p ∈ S, (p-1)
def fraction (S : Finset ℕ) : ℚ := (tot S : ℚ) / divisor S
def density (S : Finset ℕ) : ℚ := fraction (Q5 \ S) / (2 * divisor S)

theorem qprime : ∀ p ∈ Q5, p.Prime := by decide

private theorem dpos {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) : 0 < divisor S :=
  prod_pos fun p hp => (hs p hp).pos

theorem fraction_eq {S : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p) :
    (fraction S : ℝ) = ∏ p ∈ S, (1-1/(p:ℝ)) := by
  unfold fraction
  push_cast
  simp only [tot,divisor,Nat.cast_prod,← prod_div_distrib]
  apply prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (hs p hp).one_lt.le,Nat.cast_one]
  field_simp [(Nat.cast_ne_zero.mpr (hs p hp).ne_zero : (p:ℝ) ≠ 0)]

private theorem pattern_dvd {S T : Finset ℕ} {n v : ℕ} (he : pattern v = S)
    (hT : T ⊆ primesFrom 17 n) (hvT : T ⊆ v.primeFactors) :
    divisor S * divisor T ∣ v := by
  have hdis : Disjoint S T := by
    rw [disjoint_left]
    intro p hp ht
    have hq : p ∈ Q5 := (mem_inter.mp (he ▸ hp : p ∈ pattern v)).1
    have h₁ : ∀ q ∈ Q5, q < 17 := by decide
    have h₂ := (mem_Icc.mp (mem_filter.mp (hT ht)).1).1
    exact (h₁ p hq).not_ge h₂
  have hu : S ∪ T ⊆ v.primeFactors := union_subset
    (he ▸ (inter_subset_right : pattern v ⊆ v.primeFactors)) hvT
  unfold divisor
  rw [← prod_union hdis]
  exact (prod_dvd_prod_of_subset _ _ id hu).trans (Nat.prod_primeFactors_dvd _)

private theorem odd_class_count {n D : ℕ} (hd : 0 < D) {V S : Finset ℕ}
    (hV : V ⊆ odds n) (he : ∀ v ∈ V, pattern v = S) (hD : ∀ v ∈ V, D ∣ v) :
    (V.card : ℝ) ≤ (fraction (Q5 \ S):ℝ) * (n:ℝ) / (2 * D) + 9 := by
  let R := Q5 \ S
  let x := n / D
  have hR : R ⊆ Q5 := sdiff_subset
  have hpr p (hp : p ∈ R) := qprime p (hR hp)
  have htwo : 2 ∉ R := fun h => (by decide : 2 ∉ Q5) (hR h)
  have hc : V.card ≤ coprimeCount x (insert 2 R) := by
    apply card_le_card_of_injOn (fun v => v/D)
    · intro v hv
      obtain ⟨hi,ho⟩ := mem_filter.mp (hV hv)
      obtain ⟨hv₀,hvn⟩ := mem_Icc.mp hi
      have hmul := Nat.div_mul_cancel (hD v hv)
      have hvd : 1 ≤ v/D := Nat.div_pos (Nat.le_of_dvd hv₀ (hD v hv)) hd
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hvd,Nat.div_le_div_right hvn⟩,?_⟩
      intro p hp hpd
      have hpv : p ∣ v := hmul ▸ dvd_mul_of_dvd_left hpd D
      rcases mem_insert.mp hp with rfl | hr
      · exact ho.not_two_dvd_nat hpv
      · have hnot := (mem_sdiff.mp hr).2
        apply hnot
        rw [← he v hv]
        exact mem_inter.mpr ⟨hR hr,Nat.mem_primeFactors.mpr ⟨hpr _ hr,hpv,by omega⟩⟩
    · intro a ha b hb hab
      exact (Nat.div_mul_cancel (hD a ha)).symm.trans
        ((congrArg (· * D) hab).trans (Nat.div_mul_cancel (hD b hb)))
  have hsum : (coprimeCount x (insert 2 R):ℝ) + coprimeCount (x/2) R = coprimeCount x R := by
    exact_mod_cast coprimeCount_insert_add x 2 R Nat.prime_two hpr htwo
  have h₁ := (abs_le.mp (subsetQ5_discrepancy hR x)).2
  have h₂ := (abs_le.mp (subsetQ5_discrepancy hR (x/2))).1
  let f : ℝ := fraction R
  have hfrac : f = ∏ p ∈ R, (1-1/(p:ℝ)) := fraction_eq hpr
  rw [← hfrac] at h₁ h₂
  have hf : 0 ≤ f := hfrac ▸ prod_one_sub_inv_nonneg hpr
  have hf₁ : f ≤ 1 := hfrac ▸ prod_one_sub_inv_le_one hpr
  have hround : (x:ℝ) ≤ 2*((x/2:ℕ):ℝ)+1 := by exact_mod_cast (show x ≤ 2*(x/2)+1 by omega)
  have hx : (x:ℝ) ≤ n/(D:ℝ) := Nat.cast_div_le
  change _ ≤ f * n / (2*D) + 9
  rw [show f * n / (2*(D:ℝ)) = f * (n/D)/2 by ring]
  unfold DQ at h₁ h₂
  nlinarith only [h₁,h₂,hsum,Nat.cast_le (α := ℝ) |>.mpr hc,
    mul_le_mul_of_nonneg_right hround hf,mul_le_mul_of_nonneg_right hx hf,hf₁]

private def fiber (V : Finset ℕ) (T : Finset ℕ) := V.filter (T ⊆ ·.primeFactors)

theorem class_moment {n : ℕ} (hn : 1000000000 ≤ n) {S V : Finset ℕ} (hS : S ⊆ Q5)
    (hV : V ⊆ odds n) (he : ∀ v ∈ V, pattern v = S) :
    ∑ v ∈ V, ∏ p ∈ primesFrom 17 n ∩ v.primeFactors, (1 + gain 36 p) ≤
      n * ((147/100:ℝ)*density S + (225/100)/(divisor S:ℝ) + 81/1000000000) := by
  let P := primesFrom 17 n
  let G : Finset (Finset ℕ) := {∅,{17}}
  have h17 : 17 ∈ P := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,by decide⟩
  have hG : G ⊆ P.powerset := by
    intro T ht
    rcases mem_insert.mp ht with rfl | h
    · exact mem_powerset.mpr (empty_subset _)
    · rw [mem_singleton.mp h]
      exact mem_powerset.mpr (singleton_subset_iff.mpr h17)
  let g := gain 36
  let w (T : Finset ℕ) := ∏ p ∈ T, g p
  let u (T : Finset ℕ) := ∏ p ∈ T, (g p / p)
  have hw {T} (hT : T ⊆ P) : 0 ≤ w T := prod_nonneg fun p hp =>
    gain_nonneg _ (mem_filter.mp (hT hp)).2.two_le
  have hu T : u T = w T / divisor T := by simp [u,w,divisor,prod_div_distrib]
  have hf {T} (hT : T ⊆ P) (v) (hv : v ∈ fiber V T) : divisor S * divisor T ∣ v :=
    pattern_dvd (he v (mem_filter.mp hv).1) hT (mem_filter.mp hv).2
  have hdS := dpos (fun p hp => qprime p (hS hp))
  have hd : (0:ℝ) < divisor S := by exact_mod_cast hdS
  have hc {T} (hT : T ⊆ P) : w T * ((fiber V T).card : ℝ) ≤ n / (divisor S:ℝ) * u T := by
    have hsub : fiber V T ⊆ (odds n).filter (divisor S * divisor T ∣ ·) := fun v hv =>
      mem_filter.mpr ⟨hV (mem_filter.mp hv).1,hf hT v hv⟩
    have h := (Nat.cast_le (α := ℝ)).mpr (card_le_card hsub) |>.trans
      (divisor_count (n := n) (filter_subset _ _) _)
    rw [Nat.cast_mul] at h
    rw [hu]
    simpa [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using mul_le_mul_of_nonneg_left h (hw hT)
  have hr {T} (hT : T ⊆ P) :
      ((fiber V T).card : ℝ) ≤ n / (divisor T:ℝ) * density S + 9 := by
    have hdT := dpos (fun p hp => (mem_filter.mp (hT hp)).2)
    have h := odd_class_count (hd := Nat.mul_pos hdS hdT)
      ((filter_subset _ V).trans hV) (fun v hv => he v (mem_filter.mp hv).1) (hf hT)
    simpa [fiber,density,Rat.cast_div,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using h
  have hr₀ := hr (empty_subset P)
  have hr₁ := hr (singleton_subset_iff.mpr h17)
  simp only [divisor,prod_empty,prod_singleton,Nat.cast_one,div_one] at hr₀ hr₁
  have huEuler := euler_thirtysix (by omega : 1000 ≤ n)
  rw [prod_one_add] at huEuler
  change ∑ T ∈ P.powerset, u T ≤ _ at huEuler
  rw [← sum_sdiff hG] at huEuler
  have hex : ∑ T ∈ P.powerset \ G, w T * ((fiber V T).card : ℝ) ≤
      n / (divisor S:ℝ) * (∑ T ∈ P.powerset \ G, u T) := by
    rw [mul_sum]
    exact sum_le_sum fun T h => hc (mem_powerset.mp (mem_sdiff.mp h).1)
  rw [expand_moment]
  change ∑ T ∈ P.powerset, w T * ((fiber V T).card : ℝ) ≤ _
  rw [← sum_sdiff hG]
  have hUG : ∑ T ∈ G, u T = 1+g 17/17 := by simp [G,u]
  have hWG : (∑ T ∈ G, w T * ((fiber V T).card : ℝ)) =
      (fiber V ∅).card + g 17 * ((fiber V {17}).card : ℝ) := by simp [G,w]
  rw [hUG] at huEuler
  rw [hWG]
  have hg : 786/100 ≤ g 17 ∧ g 17 ≤ 787/100 := by norm_num [g,gain]
  have hg₀ := gain_nonneg 36 (by decide : 2 ≤ 17)
  have hnR : (1000000000:ℝ) ≤ n := by exact_mod_cast hn
  have hdens : 0 ≤ (density S : ℝ) := by unfold density fraction; push_cast; positivity
  have hsum : ∑ T ∈ P.powerset \ G, u T ≤ 225/100 := by
    linarith only [huEuler,hg.1]
  have hres := hex.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have hweighted := mul_le_mul hg.2 hr₁ (by positivity) (by norm_num)
  norm_num1 at hweighted
  refine (add_le_add hres (add_le_add hr₀ hweighted)).trans ?_
  ring_nf
  linarith only [hnR,mul_nonneg (Nat.cast_nonneg n) hdens]

def classBound (t : ℚ) (S : Finset ℕ) : ℚ :=
  min (density S + 9/1000000000)
    ((t / fraction S)^36 * (147/100 * density S + (225/100)/divisor S + 81/1000000000))

def bound (t : ℚ) := ∑ S ∈ Q5.powerset, classBound t S

private theorem split_factors {n v : ℕ} (hv : v ∈ odds n) :
    v.primeFactors = pattern v ∪ (primesFrom 17 n ∩ v.primeFactors) := by
  have hsmall : ∀ i : Fin 17, i.val.Prime → i.val ≠ 2 → i.val ∈ Q5 := by decide
  ext p
  simp only [pattern,mem_union,mem_inter]
  constructor
  · intro hp
    obtain ⟨hi,ho⟩ := mem_filter.mp hv
    obtain ⟨hpr,hd,h₀⟩ := Nat.mem_primeFactors.mp hp
    by_cases h : p < 17
    · exact Or.inl ⟨hsmall ⟨p,h⟩ hpr (by rintro rfl; exact ho.not_two_dvd_nat hd),hp⟩
    · exact Or.inr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,
        (Nat.le_of_dvd (by omega) hd).trans (mem_Icc.mp hi).2⟩,hpr⟩,hp⟩
  · tauto

private theorem one_class {n : ℕ} (hn : 1000000000 ≤ n) {S V : Finset ℕ} (hS : S ⊆ Q5)
    (hV : V ⊆ odds n) (he : ∀ v ∈ V, pattern v = S) (t : ℚ) (ht : ∀ v ∈ V, rho v ≤ t) :
    (V.card:ℝ) ≤ n * (classBound t S : ℝ) := by
  have hpr p (hp : p ∈ S) := qprime p (hS hp)
  have hdS := dpos hpr
  have hsplit : Disjoint S (primesFrom 17 n) := by
    apply disjoint_left.mpr
    intro p hp h
    exact ((by decide : ∀ q ∈ Q5, q < 17) p (hS hp)).not_ge (mem_Icc.mp (mem_filter.mp h).1).1
  have raw := odd_class_count hdS hV he (fun v hv =>
    (prod_dvd_prod_of_subset _ _ id ((he v hv) ▸ (inter_subset_right : pattern v ⊆ v.primeFactors))).trans
      (Nat.prod_primeFactors_dvd _))
  have hraw : (V.card:ℝ) ≤ n * ((density S:ℝ) + 9/1000000000) := by
    unfold density
    push_cast
    have hn' : (1000000000:ℝ) ≤ n := by exact_mod_cast hn
    ring_nf at raw ⊢
    linarith
  have rank : (V.card:ℝ) ≤ (((t:ℝ) / fraction S)^36) *
      (∑ v ∈ V, ∏ p ∈ primesFrom 17 n ∩ v.primeFactors, (1 + gain 36 p)) := by
    rw [mul_sum]
    calc
      _ = ∑ _v ∈ V, (1:ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro v hv
        let R := primesFrom 17 n ∩ v.primeFactors
        have h₀ := (mem_Icc.mp (mem_filter.mp (hV hv)).1).1
        have hprod : rho v = (fraction S:ℝ) * ∏ p ∈ R, (1-1/(p:ℝ)) := by
          rw [fraction_eq hpr,rho_eq_prod h₀]
          conv_lhs => rw [split_factors (hV hv),he v hv,prod_union (hsplit.mono_right inter_subset_left)]
        change 1 ≤ ((t:ℝ)/fraction S)^36 * ∏ p ∈ R, (1+gain 36 p)
        rw [← inverse_factors (fun p hp => Nat.prime_of_mem_primeFactors (mem_inter.mp hp).2),
          ← mul_pow, ← div_eq_mul_inv, div_div, ← hprod]
        apply one_le_pow₀
        exact (le_div_iff₀ (rho_pos h₀)).mpr (by simpa using ht v hv)
  have hmoment := rank.trans (mul_le_mul_of_nonneg_left (class_moment hn hS hV he) (by positivity))
  unfold classBound
  push_cast
  rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg n)]
  exact le_min hraw (by convert hmoment using 1; ring)

theorem distribution {n : ℕ} (hn : 1000000000 ≤ n) {V : Finset ℕ} (hV : V ⊆ odds n)
    (t : ℚ) (ht : ∀ v ∈ V, rho v ≤ t) : (V.card:ℝ) ≤ n * (bound t : ℝ) := by
  classical
  have he := card_eq_sum_card_fiberwise (s := V) (t := Q5.powerset) (f := pattern)
    (fun _ _ => mem_powerset.mpr inter_subset_left)
  rw [he,bound,Nat.cast_sum,Rat.cast_sum,mul_sum]
  apply sum_le_sum
  intro S hs
  exact one_class hn (mem_powerset.mp hs) ((filter_subset _ V).trans hV)
    (fun v hv => (mem_filter.mp hv).2) t (fun v hv => ht v (mem_filter.mp hv).1)

end Erdos883.AnalyticTail
