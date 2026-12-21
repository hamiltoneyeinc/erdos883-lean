/-
Copyright 2026 The Formal Conjectures Authors (original `Erdos883` specification);
2026 Christopher Hamilton (complete Lean 4 proof of Erdős Problem #883 Parts (i) and (ii)).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Erdos883.Defs
import Erdos883.SmallRange
import Erdos883.MidRange
import Erdos883.AnalyticMid
import Erdos883.AnalyticTail
import Erdos883.Part2

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Erdős Problem #883 (`JSP-000734`) — Palomar Solution Module (`Solution.lean`)

Declares `Erdos883.erdos_883.parts.i` and `Erdos883.erdos_883.parts.ii` once,
matching `Challenge.lean` token-for-token, by composing the leaf proof modules
directly (`SmallRange`, `MidRange`, `AnalyticMid`, `AnalyticTail`, `Part2`)
WITHOUT importing `Erdos883.Main` (which declares the same theorem names for
the standalone v4.33.1 repository).

Note: `Erdos883/*.lean` modules must be ported with `module` headers on a NEW
branch (`palomar-v4.37.1`) without modifying `main`
(`7309ba560c2096927bc793d872201b6924f1f811`).
-/

@[expose] public section

open Filter

namespace Erdos883

theorem erdos_883.parts.i :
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

theorem erdos_883.parts.ii :
    ∀ l : ℕ, 1 ≤ l → ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 n →
      n / 2 + n / 3 - n / 6 < A.card →
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (![1, l, l] i))).IsContained
        (coprimeGraph.induce (A : Set ℕ)) :=
  erdos_883_part_ii

end Erdos883
