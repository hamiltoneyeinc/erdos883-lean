/-
Copyright 2026 The Formal Conjectures Authors (original `Erdos883` specification);
2026 Christopher Hamilton (Palomar stock-Mathlib Challenge boundary for Erdős Problem #883).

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

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Erdős Problem #883 (`JSP-000734`) — Palomar Challenge Specification (`Challenge.lean`)

Stock-Mathlib challenge boundary matching `FormalConjectures/ErdosProblems/883.lean`
and `FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Circumference.lean`
verbatim for both Part (i) (`Erdos883.erdos_883.parts.i`) and Part (ii)
(`Erdos883.erdos_883.parts.ii`).

NOTE: Skeleton staged on a separate path without modifying `main` SHA
`7309ba560c2096927bc793d872201b6924f1f811`. Not yet compiled against Lean v4.37.1
(only v4.33.1 is installed locally).
-/

@[expose] public section

open Filter

namespace SimpleGraph

/-- `G.cycleLengths` is the set of lengths of the cycles in `G`. -/
def cycleLengths {α : Type*} (G : SimpleGraph α) : Set ℕ :=
  {m | ∃ (a : α) (w : G.Walk a a), w.IsCycle ∧ w.length = m}

/-- `G.oddCycleLengths` is the set of lengths of odd cycles in `G`. -/
def oddCycleLengths {α : Type*} (G : SimpleGraph α) : Set ℕ :=
  {m ∈ G.cycleLengths | Odd m}

end SimpleGraph

namespace Erdos883

/-- The coprime graph on `ℕ`: two integers are joined by an edge if they are distinct and coprime. -/
def coprimeGraph : SimpleGraph ℕ :=
  SimpleGraph.fromRel Nat.Coprime

/-- Verbatim `FormalConjectures/ErdosProblems/883.lean` statement for Part (i). -/
theorem erdos_883.parts.i :
    ∀ (n : ℕ) (A : Finset ℕ),
      A ⊆ Finset.Icc 1 n →
      n / 2 + n / 3 - n / 6 < A.card →
      ∀ l : ℕ, Odd l → 3 ≤ l → l ≤ n / 3 + 1 →
        l ∈ (coprimeGraph.induce (A : Set ℕ)).oddCycleLengths := by
  sorry

/-- Verbatim `FormalConjectures/ErdosProblems/883.lean` statement for Part (ii). -/
theorem erdos_883.parts.ii :
    ∀ l : ℕ, 1 ≤ l → ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ,
      A ⊆ Finset.Icc 1 n →
      n / 2 + n / 3 - n / 6 < A.card →
      (SimpleGraph.completeMultipartiteGraph (fun i : Fin 3 ↦ Fin (![1, l, l] i))).IsContained
        (coprimeGraph.induce (A : Set ℕ)) := by
  sorry

end Erdos883
