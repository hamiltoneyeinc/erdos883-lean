module

public import Erdos883.AnalyticMidGrid

@[expose] public section

namespace Erdos883.AnalyticMid

private theorem first : blockCheck 5000 10000
    [517,625,655,696,735,779,788,805,829,873,898,900] = true := by decide +kernel

private theorem second : blockCheck 10000 20000 [522,642,713,784,827,892,900] = true := by
  decide +kernel

private theorem third : blockCheck 20000 50000 [526,649,743,805,861,900] = true := by
  decide +kernel

private theorem fourth : blockCheck 50000 200000 [529,652,745,832,900] = true := by
  decide +kernel

private theorem fifth : blockCheck 200000 1000000000
    [513,626,640,660,693,719,767,809,838,882,900] = true := by decide +kernel

theorem blocks {n : ℕ} (h₁ : 5000 ≤ n) (h₂ : n ≤ 1000000000) :
    ∃ lo hi grid, 5000 ≤ lo ∧ lo ≤ n ∧ n ≤ hi ∧ hi ≤ 1000000000 ∧ blockCheck lo hi grid = true := by
  by_cases a : n ≤ 10000
  · exact ⟨_,_,_,by decide,h₁,a,by decide,first⟩
  by_cases b : n ≤ 20000
  · exact ⟨_,_,_,by decide,by omega,b,by decide,second⟩
  by_cases c : n ≤ 50000
  · exact ⟨_,_,_,by decide,by omega,c,by decide,third⟩
  by_cases d : n ≤ 200000
  · exact ⟨_,_,_,by decide,by omega,d,by decide,fourth⟩
  exact ⟨_,_,_,by decide,by omega,h₂,by decide,fifth⟩

end Erdos883.AnalyticMid
