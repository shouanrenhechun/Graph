import DirectionA.PathThreeRepair
import DirectionA.EqualityClassification

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators

/-- An induced subgraph of a graph of order at most one still has order at most one. -/
theorem order_le_one_hereditary {V : Type*} :
    HereditaryOn (fun D : Finset V => D.card ≤ 1) :=
  fun _ _ hAB hB => (card_le_card hAB).trans hB

/-- On two isolated vertices, adding the second vertex violates the order bound. -/
theorem order_le_one_not_closedUnderIsolated :
    ¬ ClosedUnderIsolated (⊥ : SimpleGraph Bool) (fun D => D.card ≤ 1) := by
  intro h
  have hh := h.2 {false} {true} (by decide) (by decide)
    (by simp) (by simp)
  exact (by decide : ¬ (({false} ∪ {true} : Finset Bool).card ≤ 1)) hh

/-- At zero weights both the genuine maximum and the permutation lower bound vanish. -/
theorem zero_weight_selection_equality {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (C : Finset V) (k : ℕ) :
    beta C (DegenerateOn G k) (degenerate_empty G k) (fun _ => 0) = 0 ∧
    beta C (DegenerateOn G k) (degenerate_empty G k) (fun _ => 0) =
      ∑ v ∈ C, (0 : ℝ) * selectionProbability k (degreeIn G C v) := by
  obtain ⟨F, _, _, hF⟩ := beta_attained C (DegenerateOn G k) (degenerate_empty G k)
    (fun _ => 0)
  simp only [sum_const_zero] at hF
  exact ⟨hF.symm, by simp [← hF]⟩

private theorem pathThree_degree_formula (v : Fin 3) :
    degreeIn pathThree univ v = if v = 1 then 2 else 1 := by
  have hu : (univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  fin_cases v <;> norm_num [degreeIn, neighbors, hu, pathThree, filter_insert, filter_singleton]

theorem pathThree_not_twinEdges : ¬ TwinEdges pathThree univ := by
  intro ht
  have he := congrArg Finset.card (ht 0 (mem_univ _) 1 (mem_univ _) (by decide))
  norm_num [card_closedWithin, pathThree_degree_formula] at he

/-- The zero-weight example meets the minimum-degree hypothesis at k = 0. -/
theorem pathThree_zero_weight_rigidity_counterexample :
    (∀ v ∈ (univ : Finset (Fin 3)), 1 ≤ degreeIn pathThree univ v) ∧
    beta univ (DegenerateOn pathThree 0) (degenerate_empty pathThree 0) (fun _ => 0) =
      (∑ v : Fin 3, (0 : ℝ) * selectionProbability 0 (degreeIn pathThree univ v)) ∧
    ¬ TwinEdges pathThree univ := by
  refine ⟨fun v _ => ?_, (zero_weight_selection_equality pathThree univ 0).2, pathThree_not_twinEdges⟩
  rw [pathThree_degree_formula]
  split <;> decide

theorem pathThree_univ_degenerate (k : ℕ) (hk : 1 ≤ k) : DegenerateOn pathThree k univ := by
  have horder : OneEarlier pathThree Fin.val univ := by
    dsimp [OneEarlier, pathThree]
    decide
  have hone := forest_degenerate_one (oneEarlier_forest Fin.val_injective horder)
  intro S hS hne
  obtain ⟨v, hv, hd⟩ := hone S hS hne
  exact ⟨v, hv, hd.trans hk⟩

/-- With unit weights the entire path attains the actual maximum of three. -/
theorem pathThree_unit_weight_beta (k : ℕ) (hk : 1 ≤ k) :
    beta univ (DegenerateOn pathThree k) (degenerate_empty pathThree k) (fun _ => 1) = 3 := by
  obtain ⟨F, _, _, hF⟩ := beta_attained univ (DegenerateOn pathThree k)
    (degenerate_empty pathThree k) (fun _ => 1)
  have hcard : F.card ≤ 3 := by simpa using card_le_univ F
  have hmem : (univ : Finset (Fin 3)) ∈ feasibleSelections univ (DegenerateOn pathThree k) := by
    simp [feasibleSelections, pathThree_univ_degenerate k hk]
  have hlo : (∑ _v : Fin 3, (1 : ℝ)) ≤
      beta univ (DegenerateOn pathThree k) (degenerate_empty pathThree k) (fun _ => 1) :=
    le_sup' (fun S : Finset (Fin 3) => ∑ _v ∈ S, (1 : ℝ)) hmem
  apply le_antisymm _ (by simpa using hlo)
  rw [← hF]
  simpa using (show (F.card : ℝ) ≤ 3 by exact_mod_cast hcard)

/-- At k = 1 the path is a forest and the whole path is optimal, while its mean is 8/3. -/
theorem pathThree_one_unit_weight_mean :
    (∑ v : Fin 3, (1 : ℝ) * selectionProbability 1 (degreeIn pathThree univ v)) = 8 / 3 := by
  norm_num [Fin.sum_univ_succ, pathThree_degree_formula, selectionProbability]

/-- At k = 2 and positive unit weights this non-clique component attains the bound. -/
theorem pathThree_two_positive_rigidity_counterexample :
    beta univ (DegenerateOn pathThree 2) (degenerate_empty pathThree 2) (fun _ => 1) =
      (∑ v : Fin 3, (1 : ℝ) * selectionProbability 2 (degreeIn pathThree univ v)) ∧
    ¬ TwinEdges pathThree univ := by
  refine ⟨?_, pathThree_not_twinEdges⟩
  rw [pathThree_unit_weight_beta 2 (by decide)]
  norm_num [Fin.sum_univ_succ, pathThree_degree_formula, selectionProbability]

end DirectionA
