import DirectionA.FixedParameterExpansion
import DominationTransfer.Consistency
import ForestBipartite.Main

namespace DirectionA
open ForestBipartite DominationTransfer Filter Asymptotics
open scoped Topology

/-- The actual supremum constants agree pointwise, by the already proved
equivalence between 1-degeneracy and induced forests. -/
theorem cDegenerate_one_eq_forest (Δ : ℕ) : cDegenerate Δ 1=cForest Δ := by
  unfold cDegenerate cProperty cForest
  congr 1
  apply congrArg (ratioSet Δ)
  funext K
  change gamma K.graph (DegenerateOn K.graph 1) _=gammaForest K.graph
  exact gamma_forest_consistency K.graph

theorem fixed_forest_constant_expansion_isBigO :
    (fun d : ℕ => cForest d-(1-(3+2*Real.sqrt 2)/(d:ℝ))) =O[atTop]
      (fun d : ℕ => 1/(d:ℝ)^2) := by
  simpa only [cDegenerate_one_eq_forest] using fixed_one_extremal_expansion_isBigO

theorem fixed_bipartite_constant_expansion_isBigO :
    (fun d : ℕ => cBip d-(1-(3+2*Real.sqrt 2)/(d:ℝ))) =O[atTop]
      (fun d : ℕ => 1/(d:ℝ)^2) := by
  apply fixed_forest_constant_expansion_isBigO.congr' _ Filter.EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 4] with d hd
  have he := ForestBipartite.main_exact_constant d hd
  rw [he.1,he.2]

end DirectionA
