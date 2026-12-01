import DirectionA.CubicPurification

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Only same-owner or different-core-block external pairs are forbidden;
cross edges between the two owners of one six-point block are retained. -/
def CubicForbiddenPair {G : SimpleGraph V} (K : Allocation G) (q r : V) : Prop :=
  ∃ c d : K.C, CleanCoreAt G K.C (criticalGoodCores K 0) c ∧
    CleanCoreAt G K.C (criticalGoodCores K 0) d ∧ q ∈ K.part c.val ∧ r ∈ K.part d.val ∧
    (c.val = d.val ∨ closedWithin G K.C c.val ≠ closedWithin G K.C d.val)

theorem cubic_forbidden_pair_symm {G : SimpleGraph V} (K : Allocation G) {q r : V}
    (h : CubicForbiddenPair K q r) : CubicForbiddenPair K r q := by
  obtain ⟨c,d,hc,hd,hq,hr,he⟩ := h
  exact ⟨d,c,hd,hc,hr,hq,he.elim (fun h => Or.inl h.symm) (fun h => Or.inr (fun e => h e.symm))⟩

def cubicForbiddenGraph {G : SimpleGraph V} (K : Allocation G) : SimpleGraph V where
  Adj q r := G.Adj q r ∧ CubicForbiddenPair K q r
  symm := ⟨fun _ _ h => ⟨h.1.symm,cubic_forbidden_pair_symm K h.2⟩⟩
  loopless := ⟨fun v h => h.1.ne rfl⟩

theorem cubic_forbidden_frequency_lower {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) {q r : V} (h : CubicForbiddenPair K q r) :
    (1:ℝ)/4 ≤ uncoveredFrequency G (criticalSampledSelection K 0) (q,r) := by
  obtain ⟨c,d,hc,hd,hq,hr,he⟩ := h
  let B : criticalSampleBlocks K 0 := ⟨closedWithin G K.C c.val,
    (mem_criticalSampleBlocks K 0 _).mpr ⟨c,hc,rfl⟩⟩
  let D : criticalSampleBlocks K 0 := ⟨closedWithin G K.C d.val,
    (mem_criticalSampleBlocks K 0 _).mpr ⟨d,hd,rfl⟩⟩
  have hcB : c.val ∈ B.val := mem_insert_self _ _
  have hdD : d.val ∈ D.val := mem_insert_self _ _
  rcases he with hcd | hne
  · have hdB : d.val ∈ B.val := hcd ▸ hcB
    rw [critical_sample_same_block_frequency K 0 hK B hcB hdB hq hr]
    simp only [← hcd,insert_eq_of_mem (mem_singleton_self _)]
    rw [critical_block_one_avoid K 0 B hcB]
    norm_num
  · have hDB : D ≠ B := fun he => hne (congrArg Subtype.val he).symm
    rw [critical_sample_distinct_blocks_frequency K 0 hK B D hDB hcB hdD hq hr,
      independentAvoidProbability_product,critical_block_one_avoid K 0 B hcB,critical_block_one_avoid K 0 D hdD]
    norm_num

theorem cubic_forbidden_matching_common_budget {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (M : Finset (V × V))
    (hM : IsOutsideMatching (cubicForbiddenGraph K) (criticalCleanOutside K 0) M) :
    (∑ c ∈ K.C, localLoss 3 0 (K.part c).card (degreeIn G K.C c)) + selectionGap K 0 +
      (1:ℝ)/4*M.card ≤ halfDeficit G 0 := by
  letI : Nonempty (CriticalCoreSamples K 0) := criticalCoreSamples_nonempty K 0
  have hb := averaged_matching_deficit_budget K 3 0 (criticalSampledSelection K 0)
    (fun ω => (criticalSampledSelection_optimal K 0 ω).1)
    (fun ω => (criticalSampledSelection_optimal K 0 ω).2.1)
    (fun ω => (criticalSampledSelection_optimal K 0 ω).2.2.1)
    (fun ω => (criticalSampledSelection_optimal K 0 ω).2.2.2) M hM.1
    (fun e he => (hM.2 e he).2.2.1)
    (fun e he => ⟨(critical_clean_outside_owner K 0 (hM.2 e he).1).1,
      (critical_clean_outside_owner K 0 (hM.2 e he).2.1).1⟩) ((1:ℝ)/4)
    (fun e he => cubic_forbidden_frequency_lower K hK (hM.2 e he).2.2.2)
  simpa only [deficit_eq_half 3 0 (by omega)] using hb

theorem cubic_matching_stage_budget {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G 3) (M : Finset (V × V))
    (hM : IsOutsideMatching (cubicForbiddenGraph K) (criticalCleanOutside K 0) M) :
    ((criticalMatchingStageDeletion K 0 M).card:ℝ) ≤ 48*halfDeficit G 0 := by
  have hc : ((criticalMatchingStageDeletion K 0 M).card:ℝ) ≤
      (criticalPurificationDeletion K 0).card + (criticalMatchingBlockDeletion K 0 M).card := by
    exact_mod_cast card_union_le (criticalPurificationDeletion K 0) (criticalMatchingBlockDeletion K 0 M)
  have hp := cubic_purification_split_budget K hK hMax
  have hm : ((criticalMatchingBlockDeletion K 0 M).card:ℝ) ≤ 12*M.card := by
    exact_mod_cast critical_matching_block_card K 0 M
  have hb := cubic_forbidden_matching_common_budget K hK M hM
  have hL : 0 ≤ ∑ c ∈ K.C, localLoss 3 0 (K.part c).card (degreeIn G K.C c) :=
    sum_nonneg (fun c hc => localLoss_nonneg 3 0 _ _ (card_pos.mpr (K.part_nonempty c hc))
      (K.local_degree_bound 3 hMax c hc))
  have ht := selectionGap_nonneg K 0
  linarith

theorem cubic_forbidden_remaining_edges {G : SimpleGraph V} (K : Allocation G) (M : Finset (V × V))
    (hM : IsOutsideMatching (cubicForbiddenGraph K) (criticalCleanOutside K 0) M)
    (hmax : ∀ x ∈ criticalCleanOutside K 0, ∀ y ∈ criticalCleanOutside K 0,
      (cubicForbiddenGraph K).Adj x y → x ∈ matchingEndpoints M ∨ y ∈ matchingEndpoints M) :
    ∀ x ∈ criticalCleanOutside K 0, x ∉ criticalMatchingStageDeletion K 0 M →
      ∀ y ∈ criticalCleanOutside K 0, y ∉ criticalMatchingStageDeletion K 0 M →
        ¬ (G.Adj x y ∧ CubicForbiddenPair K x y) := by
  intro x hx hxkeep y hy hykeep hxy
  have hQ := fun e he => And.intro (hM.2 e he).1 (hM.2 e he).2.1
  rcases hmax x hx y hy hxy with hxM | hyM
  · exact hxkeep (mem_union_right _ (critical_matching_endpoint_deleted K 0 M hQ hxM))
  · exact hykeep (mem_union_right _ (critical_matching_endpoint_deleted K 0 M hQ hyM))

theorem exists_cubic_forbidden_matching_deletion {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G 3) :
    ∃ M : Finset (V × V), IsOutsideMatching (cubicForbiddenGraph K) (criticalCleanOutside K 0) M ∧
      ((criticalMatchingStageDeletion K 0 M).card:ℝ) ≤ 48*halfDeficit G 0 ∧
      ∀ x ∈ criticalCleanOutside K 0, x ∉ criticalMatchingStageDeletion K 0 M →
        ∀ y ∈ criticalCleanOutside K 0, y ∉ criticalMatchingStageDeletion K 0 M →
          ¬ (G.Adj x y ∧ CubicForbiddenPair K x y) := by
  obtain ⟨M,hM,hmax⟩ := exists_maximal_outside_matching (cubicForbiddenGraph K) (criticalCleanOutside K 0)
  exact ⟨M,hM,cubic_matching_stage_budget K hK hMax M hM,cubic_forbidden_remaining_edges K M hM hmax⟩

end DirectionA
