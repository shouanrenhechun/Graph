import DirectionA.CriticalFinalStability

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem cubic_nonisolated_core_good {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G 3)
    {c : V} (hc : c ∈ K.C) (hd : 0 < degreeIn G K.C c) : c ∈ criticalGoodCores K 0 := by
  have ha := least_edge_allocation_nonisolated_parts K hK hc hd
  have hb := K.local_degree_bound 3 hMax c hc
  exact mem_filter.mpr ⟨hc,by omega,by omega⟩

theorem cubic_good_core_clean {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G 3)
    {c : V} (hc : c ∈ criticalGoodCores K 0) :
    CleanCoreAt G K.C (criticalGoodCores K 0) ⟨c,(mem_filter.mp hc).1⟩ := by
  have hcC := (mem_filter.mp hc).1
  have hd : degreeIn G K.C c = 1 := (mem_filter.mp hc).2.2
  have hgood : closedWithin G K.C c ⊆ criticalGoodCores K 0 := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact hc
    · obtain ⟨hvC,hcv⟩ := mem_filter.mp hv
      have hvpos : 0 < degreeIn G K.C v := card_pos.mpr ⟨c,mem_filter.mpr ⟨hcC,hcv.symm⟩⟩
      exact cubic_nonisolated_core_good K hK hMax hvC hvpos
  apply cleanCoreAt_of_star_twins G K.C _ hcC hgood
  intro v hv
  obtain ⟨hvC,hcv⟩ := mem_filter.mp hv
  have hvg := hgood (mem_insert_of_mem (mem_filter.mpr ⟨hvC,hcv⟩))
  have hvd : degreeIn G K.C v = 1 := (mem_filter.mp hvg).2.2
  have hNc : neighbors G K.C c = {v} :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨hvC,hcv⟩))
      (by simpa only [degreeIn,neighbors,card_singleton] using hd.le) |>.symm
  have hNv : neighbors G K.C v = {c} :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨hcC,hcv.symm⟩))
      (by simpa only [degreeIn,neighbors,card_singleton] using hvd.le) |>.symm
  simp only [closedWithin,hNc,hNv,pair_comm]

theorem cubic_nonclean_good_empty {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G 3) :
    nonCleanGood G K.C (criticalGoodCores K 0) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨hcg,hn⟩ := mem_filter.mp hc
  exact hn ⟨(mem_filter.mp hcg).1,cubic_good_core_clean K hK hMax hcg⟩

theorem cubic_purification_eq_bad {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G 3) :
    criticalPurificationDeletion K 0 = ownedCoreDeletion K (criticalBadCores K 0) := by
  simp only [criticalPurificationDeletion,criticalPurificationLabels,cubic_nonclean_good_empty K hK hMax,union_empty]

theorem cubic_bad_local_owned_margin {G : SimpleGraph V} (K : Allocation G)
    (hMax : MaxDegreeLE G 3) {c : V} (hc : c ∈ criticalBadCores K 0) :
    (K.part c).card+1 ≤ 6*localLoss 3 0 (K.part c).card (degreeIn G K.C c) := by
  obtain ⟨hcC,ha,hd⟩ := critical_bad_core_data K 0 hMax hc
  have hzero : degreeIn G K.C c = 0 := by omega
  have haR : (2:ℝ) ≤ (K.part c).card := by exact_mod_cast ha
  rw [hzero,localLoss_half_factor 3 0 _ 0 (by omega),probability_small 0 0 (by omega)]
  nlinarith

theorem cubic_purification_split_budget {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G 3) :
    ((criticalPurificationDeletion K 0).card:ℝ) ≤ 6*
      (∑ c ∈ K.C, localLoss 3 0 (K.part c).card (degreeIn G K.C c)) := by
  have hc : ((ownedCoreDeletion K (criticalBadCores K 0)).card:ℝ) ≤
      ∑ c ∈ criticalBadCores K 0, ((K.part c).card+1:ℝ) := by
    exact_mod_cast ownedCoreDeletion_card_sum K (criticalBadCores K 0)
  have hm : (∑ c ∈ criticalBadCores K 0, ((K.part c).card+1:ℝ)) ≤
      6*(∑ c ∈ criticalBadCores K 0, localLoss 3 0 (K.part c).card (degreeIn G K.C c)) := by
    rw [mul_sum]
    exact sum_le_sum (fun c hc => cubic_bad_local_owned_margin K hMax hc)
  have hs : (∑ c ∈ criticalBadCores K 0, localLoss 3 0 (K.part c).card (degreeIn G K.C c)) ≤
      ∑ c ∈ K.C, localLoss 3 0 (K.part c).card (degreeIn G K.C c) := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro c hc _
    exact localLoss_nonneg 3 0 _ _ (card_pos.mpr (K.part_nonempty c hc)) (K.local_degree_bound 3 hMax c hc)
  rw [cubic_purification_eq_bad K hK hMax]
  linarith

theorem cubic_purification_budget {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G 3) :
    ((criticalPurificationDeletion K 0).card:ℝ) ≤ 6*halfDeficit G 0 := by
  have hx := cubic_purification_split_budget K hK hMax
  have hb := half_allocation_budget K 3 0 (by omega)
  have ht := selectionGap_nonneg K 0
  linarith

theorem cubic_purification_remaining_deficit {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G 3) :
    NoIsolates (G.induce {v | v ∉ criticalPurificationDeletion K 0}) ∧
      0 ≤ halfDeficit (G.induce {v | v ∉ criticalPurificationDeletion K 0}) 0 ∧
      halfDeficit (G.induce {v | v ∉ criticalPurificationDeletion K 0}) 0 ≤ 4*halfDeficit G 0 := by
  have hno : NoIsolates (G.induce {v | v ∉ criticalPurificationDeletion K 0}) :=
    owned_core_deletion_no_isolates K _ (critical_purification_labels_subset K 0)
  have hd := maxDegree_induce {v | v ∉ criticalPurificationDeletion K 0} 3 hMax
  have hn := deficit_nonneg 3 0 hno hd
  rw [deficit_eq_half (G := G.induce {v | v ∉ criticalPurificationDeletion K 0}) 3 0 (by omega)] at hn
  have hu := halfDeficit_after_deletion G 0 (criticalPurificationDeletion K 0)
  have hx := cubic_purification_budget K hK hMax
  exact ⟨hno,hn,by linarith⟩

end DirectionA
