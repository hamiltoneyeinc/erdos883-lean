module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

/-!
# Erdős Problem 883 — Canonical Definitions

Exact definitions matching `FormalConjectures/ErdosProblems/883.lean` and
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Circumference.lean`.
-/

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

/-- The extremal density threshold `T(n) = ⌊n/2⌋ + ⌊n/3⌋ - ⌊n/6⌋`. -/
def threshold (n : ℕ) : ℕ :=
  n / 2 + n / 3 - n / 6

end Erdos883
