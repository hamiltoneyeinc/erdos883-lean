module

public import Erdos883.PeriodBound
public import Erdos883.OrderedHall

@[expose] public section

/-! The first eight odd primes and a comparison at 29 control the Legendre
error for every subsequent prime-factor count. -/

namespace Erdos883.AnalyticTail
open Finset

private def firstEight : Finset ℕ := {3, 5, 7, 11, 13, 17, 19, 23}

private theorem real_prod_le_one {s : Finset ℕ} {f : ℕ → ℝ}
    (h0 : ∀ p ∈ s, 0 ≤ f p) (h1 : ∀ p ∈ s, f p ≤ 1) : ∏ p ∈ s, f p ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [prod_insert ha]
    have ha0 := h0 a (mem_insert_self a t)
    have ha1 := h1 a (mem_insert_self a t)
    have ht0 : 0 ≤ ∏ p ∈ t, f p := prod_nonneg fun p hp => h0 p (mem_insert_of_mem hp)
    have ht1 : ∏ p ∈ t, f p ≤ 1 := ih (fun p hp => h0 p (mem_insert_of_mem hp)) (fun p hp => h1 p (mem_insert_of_mem hp))
    nlinarith

private theorem real_one_le_prod {s : Finset ℕ} {f : ℕ → ℝ}
    (h1 : ∀ p ∈ s, 1 ≤ f p) : 1 ≤ ∏ p ∈ s, f p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [prod_insert ha]
    have ha1 := h1 a (mem_insert_self a t)
    have ht1 : 1 ≤ ∏ p ∈ t, f p := ih fun p hp => h1 p (mem_insert_of_mem hp)
    nlinarith

/-- Normalize at 29. Missing smaller primes and additional larger primes
both increase the normalized product. -/
private theorem compare_product {v : ℕ} (ho : Odd v) (f : ℕ → ℝ)
    (hpos : ∀ p, 2 ≤ p → 0 ≤ f p)
    (hsmall : ∀ p ∈ firstEight, f p ≤ 1) (hlarge : ∀ p, 29 ≤ p → 1 ≤ f p) :
    ∏ p ∈ firstEight, f p ≤ ∏ p ∈ v.primeFactors, f p := by
  have hb : ∀ p ∈ firstEight, 2 ≤ p := by decide
  have hlist : ∀ i : Fin 29, i.val.Prime → i.val ≠ 2 → i.val ∈ firstEight := by decide
  have h1 : ∏ p ∈ firstEight, f p ≤ ∏ p ∈ firstEight ∩ v.primeFactors, f p := by
    rw [← prod_sdiff (inter_subset_left : firstEight ∩ v.primeFactors ⊆ firstEight)]
    have hle1 : ∏ p ∈ firstEight \ (firstEight ∩ v.primeFactors), f p ≤ 1 :=
      real_prod_le_one
        (fun p hp => hpos p (hb p (mem_sdiff.mp hp).1))
        (fun p hp => hsmall p (mem_sdiff.mp hp).1)
    have hnonneg : 0 ≤ ∏ p ∈ firstEight ∩ v.primeFactors, f p :=
      prod_nonneg fun p hp => hpos p (hb p (mem_inter.mp hp).1)
    nlinarith
  have h2 : ∏ p ∈ firstEight ∩ v.primeFactors, f p ≤ ∏ p ∈ v.primeFactors, f p := by
    rw [← prod_sdiff (inter_subset_right : firstEight ∩ v.primeFactors ⊆ v.primeFactors)]
    have hge1 : 1 ≤ ∏ p ∈ v.primeFactors \ (firstEight ∩ v.primeFactors), f p := by
      apply real_one_le_prod
      intro p hp
      obtain ⟨hpv, hi⟩ := mem_sdiff.mp hp
      apply hlarge
      by_contra! h
      have hne : p ≠ 2 := by
        rintro rfl
        exact ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hpv)
      exact hi (mem_inter.mpr ⟨hlist ⟨p, h⟩ (Nat.prime_of_mem_primeFactors hpv) hne, hpv⟩)
    have hnonneg : 0 ≤ ∏ p ∈ firstEight ∩ v.primeFactors, f p :=
      prod_nonneg fun p hp => hpos p (Nat.prime_of_mem_primeFactors (mem_inter.mp hp).2).two_le
    nlinarith
  exact h1.trans h2

private theorem primorial_bounds {v : ℕ} (hv : 0 < v) (ho : Odd v) :
    111546435 / (29:ℝ)^8 ≤ v / (29:ℝ)^v.primeFactors.card ∧
    (36495360 / 111546435 : ℝ) / (28/29:ℝ)^8 ≤ rho v / (28/29:ℝ)^v.primeFactors.card := by
  have hsmall : ∀ p ∈ firstEight, 2 ≤ p ∧ p ≤ 29 := by decide
  have h := compare_product ho (fun p => (p:ℝ)/29) (by intros; positivity)
    (fun p hp => (div_le_one (by norm_num)).mpr (by exact_mod_cast (hsmall p hp).2))
    (fun p hp => (one_le_div (by norm_num)).mpr (by exact_mod_cast hp))
  have h' := compare_product ho (fun p => (1-1/(p:ℝ))/(28/29))
    (by intro p hp; have : (2:ℝ) ≤ p := by exact_mod_cast hp
        exact div_nonneg (sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))) (by norm_num))
    (by intro p hp
        obtain ⟨a,b⟩ := hsmall p hp
        have ha : (2:ℝ) ≤ p := by exact_mod_cast a
        have hb : (p:ℝ) ≤ 29 := by exact_mod_cast b
        rw [div_le_iff₀ (by norm_num)]
        linarith [(le_div_iff₀ (by linarith : 0 < (p:ℝ))).mpr
          (show (1/29:ℝ)*p ≤ 1 by linarith)])
    (by intro p hp
        have ha : (29:ℝ) ≤ p := by exact_mod_cast hp
        rw [le_div_iff₀ (by norm_num)]
        linarith [(div_le_iff₀ (by linarith : 0 < (p:ℝ))).mpr
          (show (1:ℝ) ≤ 1/29*p by linarith)])
  have prod_le : (∏ p ∈ v.primeFactors, (p:ℝ)) ≤ v := by
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hv (Nat.prod_primeFactors_dvd v)
  simp only [prod_div_distrib, prod_const] at h h'
  rw [← rho_eq_prod hv] at h'
  constructor
  · refine le_trans ?_ (div_le_div_of_nonneg_right prod_le (by positivity))
    norm_num [firstEight] at h ⊢
    exact h
  · norm_num [firstEight, div_pow] at h' ⊢
    exact h'

theorem weight_bounds {n v : ℕ} (hn : 1000000000 ≤ n) (hv : v ∈ odds n) :
    971/1000 * rho v ≤ wt (n/2) v ∧
    rho v - 91/10000 ≤ wt (n/2) v ∧ rho v - 65/10000 ≤ wt n v := by
  obtain ⟨hi,ho⟩ := mem_filter.mp hv
  obtain ⟨hv₀,hvn⟩ := mem_Icc.mp hi
  obtain ⟨hprod,hrho⟩ := primorial_bounds hv₀ ho
  let k := v.primeFactors.card
  let z := Real.sqrt (2*((n/2:ℕ):ℝ))
  have hq : 999999999 ≤ 2*(n/2) := by omega
  have hz : (31500:ℝ) ≤ z := by
    apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
    exact le_trans (by norm_num : (31500:ℝ)^2 ≤ 999999999) (by exact_mod_cast hq)
  have hmain : (2:ℝ)^k ≤ 91/10000*z ∧ (2:ℝ)^k ≤ 29/1000*rho v*z := by
    by_cases hk : k ≤ 8
    · have hpow : (2:ℝ)^k ≤ 256 := by
        calc
          (2:ℝ)^k ≤ (2:ℝ)^8 := pow_le_pow_right₀ (by norm_num) hk
          _ = 256 := by norm_num
      have hbase := (le_div_iff₀ (by positivity)).mp hrho
      have hscale := pow_le_pow_of_le_one (by norm_num : 0 ≤ (28/29:ℝ)) (by norm_num) hk
      change _ ≤ (28/29:ℝ)^k at hscale
      change _ * (28/29:ℝ)^k ≤ rho v at hbase
      have hr : 32/100 ≤ rho v := by norm_num at hbase hscale; linarith
      constructor
      · linarith
      · nlinarith [mul_le_mul hr hz (by norm_num) (rho_pos hv₀).le]
    · obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show 9 ≤ k by omega)
      change _ ≤ (v:ℝ) / 29^k at hprod
      change _ ≤ rho v / (28/29)^k at hrho
      rw [hj,pow_add] at hprod hrho ⊢
      have hp := (le_div_iff₀ (by positivity)).mp hprod
      have hr := (le_div_iff₀ (by positivity)).mp hrho
      norm_num1 at hp hr
      have hcmp : 999 * v ≤ 1000 * (2 * (n/2)) := by omega
      have hcmpR : 999*(v:ℝ) ≤ 1000*(2*((n/2:ℕ):ℝ)) := by exact_mod_cast hcmp
      have hl : 56600*(3:ℝ)^j ≤ z := by
        apply (Real.le_sqrt (by positivity) (by positivity)).mpr
        rw [mul_pow, ← pow_mul, Nat.mul_comm j 2, pow_mul]
        have h9 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3^2) (by norm_num : (3:ℝ)^2 ≤ 29) j
        norm_num1 at h9 ⊢
        linarith only [hp,hcmpR,h9,pow_nonneg (by norm_num : (0:ℝ) ≤ 29) j]
      have h2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 3) j
      have h3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 28/29*3) j
      rw [mul_pow] at h3
      have hm := mul_le_mul hr hl (by positivity) (rho_pos hv₀).le
      constructor <;> nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 2) j]
  have hfull : 7/5*z ≤ Real.sqrt (2*(n:ℝ)) := by
    have hhalf : 2 * (n/2) ≤ n := by omega
    have hhalfR : 2*((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast hhalf
    apply (Real.le_sqrt (by dsimp [z]; positivity) (by positivity)).mpr
    dsimp [z]
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith
  have hz' : 0 < z := by linarith
  obtain ⟨ha,hm⟩ := hmain
  have ha' := (div_le_iff₀ hz').mpr ha
  have hm' := (div_le_iff₀ hz').mpr hm
  have hf := (div_le_iff₀ (show 0 < Real.sqrt (2*(n:ℝ)) by linarith)).mpr
    (show (2:ℝ)^k ≤ 65/10000*Real.sqrt (2*(n:ℝ)) by linarith)
  change _ ≤ rho v - (2:ℝ)^k/z ∧ _ ≤ rho v - (2:ℝ)^k/z ∧ _ ≤ rho v - _ / _
  exact ⟨by linarith, by linarith, by linarith⟩

theorem pair_bound {n x : ℕ} (hx : 0 < x) : weightPairBound n x (wt x) := by
  intro u hu v hv huv t ht htu htv
  have h := adjusted_product_bound (mem_Icc.mp (mem_filter.mp hu).1).1
    (mem_Icc.mp (mem_filter.mp hv).1).1 huv hx (ht.trans htu) (ht.trans htv)
  calc
    (x:ℝ)*t^2 = (x:ℝ)*(t*t) := by ring
    _ ≤ (x:ℝ)*(wt x u*wt x v) := mul_le_mul_of_nonneg_left (mul_le_mul htu htv ht (ht.trans htu)) (by positivity)
    _ < _ := by simpa [mul_assoc, pairPool] using h

end Erdos883.AnalyticTail
