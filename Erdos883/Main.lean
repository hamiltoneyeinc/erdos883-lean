module

public import Erdos883.Defs
public import Erdos883.SmallRange
public import Erdos883.MidRange
public import Erdos883.AnalyticMid
public import Erdos883.AnalyticTail
public import Erdos883.Part2

@[expose] public section

/-!
# Erdős Problem #883 (`JSP-000734`) — Complete Resolution (Parts (i) and (ii))

Combines all verified ranges of Part (i) (`n ≤ 255`, `256 ≤ n ≤ 5,000`,
`5,000 ≤ n ≤ 10^9`, and `n ≥ 10^9`) and Part (ii) (`Erdos883.erdos_883_part_ii`)
into the exact verbatim statements of `FormalConjectures/ErdosProblems/883.lean`.

Both top-level theorems depend strictly on the standard classical Lean axioms
`{propext, Classical.choice, Quot.sound}` — zero `sorryAx`, zero custom axioms,
and zero `native_decide` / `Lean.ofReduceBool`.
-/

open Filter

namespace Erdos883

/-- Complete resolution of Erdős Problem #883, Part (i):
for all `n : ℕ` and all `A ⊆ {1, ..., n}` with `|A| > ⌊n/2⌋ + ⌊n/3⌋ - ⌊n/6⌋`,
every odd `l` with `3 ≤ l ≤ ⌊n/3⌋ + 1` occurs as an odd cycle length in
`coprimeGraph.induce A`. -/
theorem erdos_883_part_i :
    ∀ (n : ℕ) (A : Finset ℕ),
      A ⊆ Finset.Icc 1 n →
      n / 2 + n / 3 - n / 6 < A.card →
      ∀ l : ℕ, Odd l → 3 ≤ l → l ≤ n / 3 + 1 →
        l ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  intro n A hA hc l hl_odd hl3 hln
  have hth : threshold n < A.card := hc
  by_cases h1 : n ≤ 255
  · exact erdos_883_part_i_le_255 h1 hA hth hl_odd hl3 hln
  · by_cases h2 : n ≤ 5000
    · exact erdos_883_part_i_mid (by omega) h2 hA hth hl_odd hl3 hln
    · by_cases h3 : n ≤ 1000000000
      · exact erdos_883_part_i_analytic_mid (by omega) h3 hA hth hl_odd hl3 hln
      · exact erdos_883_part_i_tail (by omega) hA hth hl_odd hl3 hln

/-- Verbatim `FormalConjectures/ErdosProblems/883.lean` statement for Part (i). -/
theorem erdos_883.parts.i :
    ∀ (n : ℕ) (A : Finset ℕ),
      A ⊆ Finset.Icc 1 n →
      n / 2 + n / 3 - n / 6 < A.card →
      ∀ l : ℕ, Odd l → 3 ≤ l → l ≤ n / 3 + 1 →
        l ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths :=
  erdos_883_part_i

/-- Verbatim `FormalConjectures/ErdosProblems/883.lean` statement for Part (ii). -/
theorem erdos_883.parts.ii :
    ∀ l : ℕ, 1 ≤ l → ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 n →
      n / 2 + n / 3 - n / 6 < A.card →
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (![1, l, l] i))).IsContained
        (coprimeGraph.induce (A : Set ℕ)) :=
  erdos_883_part_ii

end Erdos883
