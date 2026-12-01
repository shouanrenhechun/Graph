import DirectionA.CubicIndependentClassification

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The paper's three structural cases, with only graph models on the right. -/
def HalfRangeComponentModel (F : SimpleGraph V) (Δ k : ℕ) : Prop :=
  if Δ ≤ 2*k+2 then HalfComponentModel F Δ
  else if k = 0 then CubicIndependentModel F else CriticalComponentModel F k

/-- A4.1.1 over its entire half range, including independent cubic exceptions. -/
theorem half_range_equality_iff_connectedComponents (G : SimpleGraph V) (Δ k : ℕ)
    (hΔ : 1 ≤ Δ) (hhalf : Δ ≤ 2*k+3) (hno : NoIsolates G) (hMax : MaxDegreeLE G Δ) :
    (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2 ↔
      ∀ c : G.ConnectedComponent, HalfRangeComponentModel c.toSimpleGraph Δ k := by
  by_cases hn : Δ ≤ 2*k+2
  · simpa only [HalfRangeComponentModel,ite_eq_left hn] using
      half_noncritical_equality_iff_connectedComponents G Δ k hΔ hno hMax hn
  · have hd : Δ = 2*k+3 := by omega
    subst Δ
    by_cases hk : k = 0
    · subst k
      simpa [HalfRangeComponentModel] using
        cubic_independent_equality_iff_connectedComponents G hno hMax
    · have hp : 1 ≤ k := by omega
      simpa only [HalfRangeComponentModel,ite_eq_right hn,ite_eq_right hk] using
        critical_equality_iff_connectedComponents G k hp hno hMax

end DirectionA
