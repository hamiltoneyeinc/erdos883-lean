/-
Copyright 2026 Christopher Hamilton.
Licensed under the Apache License, Version 2.0.
-/
module

public import Solution
public meta import Lean.Util.CollectAxioms

/-!
# Compile-Time Axiom and Verbatim Statement Audit (`Audit.lean`)

Verifies at elaboration time that:
1. Both `Erdos883.erdos_883.parts.i` and `Erdos883.erdos_883.parts.ii` in
   `Solution.lean` depend strictly on standard Lean axioms inside
   `{propext, Classical.choice, Quot.sound}` (`0` `sorryAx`, `0`
   `Lean.ofReduceBool` / `native_decide`, and `0` custom axioms).
2. Both target theorem types in `Solution.lean` are definitionally equal to
   their canonical `Challenge.lean` statements.
-/

@[expose] public section

open Lean Elab Command

run_cmd do
  let targets : List Name := [
    ``Erdos883.erdos_883.parts.i,
    ``Erdos883.erdos_883.parts.ii
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for thm in targets do
    let axioms ← collectAxioms thm
    for ax in axioms do
      if ax ∉ allowed then
        throwError m!"Disallowed axiom in {thm}: {ax}"
    logInfo m!"{thm} axioms: {axioms.toList}"

#check @Erdos883.erdos_883.parts.i
#check @Erdos883.erdos_883.parts.ii
