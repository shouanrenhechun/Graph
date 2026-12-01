import DirectionA.CriticalZeroCoreReplacement

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A zero-part independent optimum through y is a new least-edge minimum
core. An edge from a positive private point to y would destroy a private point. -/
theorem critical_positive_external_avoids_zero {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) :
    ∀ u ∈ criticalPositiveCore K, ∀ x ∈ K.part u, ∀ y ∈ criticalZeroVertices K, ¬ G.Adj x y := by
  intro u hu x hx y hy hxy
  obtain ⟨D,hyD,hD,hind,hcard⟩ := critical_zero_forced_independent K hK k hMax heq ⟨y,hy⟩
  let B := D.image Subtype.val ∪ criticalPositiveCore K
  have hB : IsLeastEdgeMinimumCore G B := critical_zero_replace_least_core K hK k hMax heq D hD hind hcard
  have huB : u ∈ B := mem_union_right _ hu
  have hyB : y ∈ B := mem_union_left _ (mem_image.mpr ⟨⟨y,hy⟩,hyD,rfl⟩)
  have hdu : 0 < degreeIn G K.C u := by rw [critical_positive_type K hK k hMax heq hu]; omega
  obtain ⟨w,hw⟩ := card_pos.mp hdu
  obtain ⟨hwC,huw⟩ := mem_filter.mp hw
  have hwS : w ∈ criticalPositiveCore K := mem_filter.mpr
    ⟨hwC,(critical_core_edge_types K hK k hMax heq (mem_filter.mp hu).1 hwC huw).2.1⟩
  have htwo := least_edge_core_two_private G hB huB (mem_union_right _ hwS) huw
  have hxn : x ∉ externalPrivateNeighbors G B u := by
    intro hp
    have he := ((mem_externalPrivateNeighbors G B u x).mp hp).2.2 y hyB hxy.symm
    exact disjoint_left.mp (critical_zero_disjoint_positive K) (he ▸ hy) hu
  have hsub : externalPrivateNeighbors G B u ⊆ (K.part u).erase x := by
    intro q hq
    obtain ⟨hqB,huq,_⟩ := (mem_externalPrivateNeighbors G B u q).mp hq
    have hqn : q ∈ neighbors G univ u := mem_filter.mpr ⟨mem_univ _,huq⟩
    rw [critical_positive_saturated K hK k hMax heq hu] at hqn
    have hqP : q ∈ K.part u := by
      rcases mem_union.mp hqn with hqC | hqP
      · obtain ⟨hqC,huq'⟩ := mem_filter.mp hqC
        have hqS : q ∈ criticalPositiveCore K := mem_filter.mpr
          ⟨hqC,(critical_core_edge_types K hK k hMax heq (mem_filter.mp hu).1 hqC huq').2.1⟩
        exact (hqB (mem_union_right _ hqS)).elim
      · exact hqP
    exact mem_erase.mpr ⟨fun he => hxn (he ▸ hq),hqP⟩
  have hle := card_le_card hsub
  rw [card_erase_of_mem hx,(mem_filter.mp hu).2] at hle
  omega

/-- Zero blocks are now closed under actual original-graph adjacency. -/
theorem critical_zero_no_escape {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) :
    ∀ x ∈ criticalZeroVertices K, ∀ y, G.Adj x y → y ∈ criticalZeroVertices K := by
  intro x hx y hxy
  have hyCQ : y ∈ K.C ∪ K.Q := by rw [K.union_eq]; exact mem_univ _
  rcases mem_union.mp hyCQ with hyC | hyQ
  · have hp : y ∈ criticalZeroCore K ∪ criticalPositiveCore K := by
      rw [(critical_core_partition K hK k hMax heq).1]; exact hyC
    rcases mem_union.mp hp with hz | hs
    · exact mem_union_left _ hz
    · exact (critical_positive_avoids_zero_vertices K hK k hMax heq y hs x hx hxy.symm).elim
  · obtain ⟨c,hc,hyc⟩ := exists_part_owner K hyQ
    have hp : c ∈ criticalZeroCore K ∪ criticalPositiveCore K := by
      rw [(critical_core_partition K hK k hMax heq).1]; exact hc
    rcases mem_union.mp hp with hz | hs
    · exact mem_union_right _ (mem_biUnion.mpr ⟨c,hz,hyc⟩)
    · exact (critical_positive_external_avoids_zero K hK k hMax heq c hs y hyc x hx hxy.symm).elim

end DirectionA
