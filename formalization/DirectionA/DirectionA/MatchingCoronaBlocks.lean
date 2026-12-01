import DirectionA.LocalCoronaIso

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem matchingStage_corona_block_iso {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hΔ : MaxDegreeLE G Δ) (M : Finset (V × V))
    (hR : ∀ e ∈ M, e.1 ∈ remainingOutside K Δ k ∧ e.2 ∈ remainingOutside K Δ k)
    (hmax : ∀ x ∈ remainingOutside K Δ k, ∀ y ∈ remainingOutside K Δ k,
      G.Adj x y → x ∈ matchingEndpoints M ∨ y ∈ matchingEndpoints M)
    {u : K.C} (hc : CleanCoreAt G K.C (goodCores K Δ k) u)
    (hwhole : Disjoint (fullBlock K u.val) (matchingStageDeletion K Δ k M)) :
    Nonempty (corona (closedWithin G K.C u.val).card (K.part u.val).card ≃g
      G.induce (fullBlock K u.val : Set V)) := by
  classical
  apply clean_private_corona_iso K Δ k u.property hc
  · intro c hcC q hqc b hb ha
    have cC := closedWithin_subset u.property hcC
    have hqB := (fullBlock_part_iff K u.property cC hqc).mpr hcC
    have hkeep : q ∉ preMatchingDeletion K Δ k := by
      intro hh
      exact disjoint_left.mp hwhole hqB (mem_union_left _ hh)
    exact preMatching_unique_core_neighbor K Δ k hΔ (c := ⟨c, cC⟩) hqc hkeep hb ha
  · intro x hxQ hxB y hyQ hyB
    exact matchingStage_outside_independent K Δ k M hR hmax x hxQ
      (fun hh => disjoint_left.mp hwhole hxB hh) y hyQ (fun hh => disjoint_left.mp hwhole hyB hh)

theorem matchingStage_block_no_escape {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hΔ : MaxDegreeLE G Δ) (M : Finset (V × V))
    (hR : ∀ e ∈ M, e.1 ∈ remainingOutside K Δ k ∧ e.2 ∈ remainingOutside K Δ k)
    (hmax : ∀ x ∈ remainingOutside K Δ k, ∀ y ∈ remainingOutside K Δ k,
      G.Adj x y → x ∈ matchingEndpoints M ∨ y ∈ matchingEndpoints M)
    {u : K.C} (hc : CleanCoreAt G K.C (goodCores K Δ k) u)
    (hwhole : Disjoint (fullBlock K u.val) (matchingStageDeletion K Δ k M)) :
    ∀ x ∈ fullBlock K u.val, ∀ y, y ∉ matchingStageDeletion K Δ k M → G.Adj x y → y ∈ fullBlock K u.val := by
  classical
  intro x hx y hyKeep hxy
  have hyCQ : y ∈ K.C ∪ K.Q := by rw [K.union_eq]; exact mem_univ _
  rcases mem_union.mp hx with hxC | hxP
  · have xC := closedWithin_subset u.property hxC
    have hxGood := clean_closed_good G K.C _ hc hxC
    rcases mem_union.mp hyCQ with hyC | hyQ
    · have hyx : y ∈ closedWithin G K.C x := mem_insert_of_mem (mem_filter.mpr ⟨hyC, hxy⟩)
      rw [clean_closed_member_same G K.C _ hc hxC] at hyx
      exact mem_union_left _ hyx
    · have hyN : y ∈ neighbors G univ x := mem_filter.mpr ⟨mem_univ _, hxy⟩
      rw [saturated_neighbors K Δ hΔ xC ((mem_goodCores K Δ k x).mp hxGood).2.2] at hyN
      rcases mem_union.mp hyN with hyC | hyP
      · exact (disjoint_left.mp K.disjoint (mem_filter.mp hyC).1 hyQ).elim
      · exact mem_union_right _ (mem_biUnion.mpr ⟨x, hxC, hyP⟩)
  · obtain ⟨c, hcC, hxc⟩ := mem_biUnion.mp hxP
    have cC := closedWithin_subset u.property hcC
    have hxQ := K.part_subset c cC hxc
    have hxB : x ∈ fullBlock K u.val := mem_union_right _ (mem_biUnion.mpr ⟨c, hcC, hxc⟩)
    have hxKeep : x ∉ matchingStageDeletion K Δ k M := fun hh => disjoint_left.mp hwhole hxB hh
    rcases mem_union.mp hyCQ with hyC | hyQ
    · have hxPre : x ∉ preMatchingDeletion K Δ k := fun hh => hxKeep (mem_union_left _ hh)
      have he := preMatching_unique_core_neighbor K Δ k hΔ (c := ⟨c, cC⟩) hxc hxPre hyC hxy.symm
      exact mem_union_left _ (he.symm ▸ hcC)
    · exact (matchingStage_outside_independent K Δ k M hR hmax x hxQ hxKeep y hyQ hyKeep hxy).elim

end DirectionA
