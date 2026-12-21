module

public import Erdos883.AnalyticTailClasses

@[expose] public section

/-! Each upper endpoint bounds every count in its cell. The lower endpoint
sets the required count for the even and all-connector tests. -/

namespace Erdos883.AnalyticTail

def evenLo (i : ℕ) : ℚ := (30+i)/100
def evenHi (i : ℕ) : ℚ := (31+i)/100
def allHi (i : ℕ) : ℚ := ((Nat.sqrt ((121+i)*100000000/240) + 1 : ℕ) : ℚ)/10000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem even_grid : ∀ i : Fin 60,
    bound (evenHi i + 91/10000) ≤ (4999/10000) * (evenLo i)^2 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem all_grid : ∀ i : Fin 40,
    1/2 + (i.val+1:ℚ)/240 ≤ (allHi i)^2 ∧
    bound (allHi i + 65/10000) ≤ 236/1000 + (i.val:ℚ)/240 := by decide +kernel

end Erdos883.AnalyticTail
