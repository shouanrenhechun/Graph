import ForestBipartite

/-! Kernel dependency audit. Run `lake env lean Audit.lean`. -/

#print axioms ForestBipartite.weighted_forest
#print axioms ForestBipartite.forest_upper_bound
#print axioms ForestBipartite.corona_gamma
#print axioms ForestBipartite.theorem_1_1_max
#print axioms ForestBipartite.theorem_1_1_closed_form
#print axioms ForestBipartite.small_exact_constant
#print axioms ForestBipartite.connected_constants
#print axioms ForestBipartite.exact_degree_constants
#print axioms ForestBipartite.gamma_six

#check ForestBipartite.theorem_1_1_closed_form
