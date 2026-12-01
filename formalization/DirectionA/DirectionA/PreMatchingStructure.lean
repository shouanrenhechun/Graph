import DirectionA.PollutionDeletion

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def preMatchingDeletion {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) : Finset V :=
  structuralCoreDeletion K Δ k ∪ pollutionDeletion K Δ k

theorem ownership_slack_cast {G : SimpleGraph V} (K : Allocation G) (Δ : ℕ)
    (hΔ : MaxDegreeLE G Δ) {b : V} (hb : b ∈ K.C) :
    ((Δ - degreeIn G K.C b - (K.part b).card : ℕ) : ℝ) =
      (Δ : ℝ) - degreeIn G K.C b - (K.part b).card := by
  have hh := K.local_degree_bound Δ hΔ b hb
  rw [Nat.cast_sub (by omega : (K.part b).card ≤ Δ - degreeIn G K.C b),
    Nat.cast_sub (by omega : degreeIn G K.C b ≤ Δ)]

theorem preMatching_deletion_bound {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ) :
    ((preMatchingDeletion K Δ k).card : ℝ) ≤
      (∑ b ∈ badCores K Δ k, (((K.part b).card : ℝ) + 1 +
        (goodSizeCap Δ k : ℝ) * goodDegreeBound Δ k * degreeIn G K.C b +
        (maximumGoodBlockSize Δ k : ℝ) * ((Δ : ℝ) - degreeIn G K.C b - (K.part b).card))) +
      32 * (Δ : ℝ)^6 * selectionGap K k := by
  classical
  have hs := structural_core_deletion_bound K Δ k hlarge
  have hp : ((pollutionDeletion K Δ k).card : ℝ) ≤ (maximumGoodBlockSize Δ k : ℝ) *
      ∑ b ∈ badCores K Δ k, ((Δ - degreeIn G K.C b - (K.part b).card : ℕ) : ℝ) := by
    exact_mod_cast pollutionDeletion_card_bound K Δ k hΔ
  have hc : ((preMatchingDeletion K Δ k).card : ℝ) ≤
      (structuralCoreDeletion K Δ k).card + (pollutionDeletion K Δ k).card := by
    exact_mod_cast card_union_le (structuralCoreDeletion K Δ k) (pollutionDeletion K Δ k)
  have he : (∑ b ∈ badCores K Δ k, ((Δ - degreeIn G K.C b - (K.part b).card : ℕ) : ℝ)) =
      ∑ b ∈ badCores K Δ k, ((Δ : ℝ) - degreeIn G K.C b - (K.part b).card) := by
    exact sum_congr rfl (fun b hb => ownership_slack_cast K Δ hΔ (mem_filter.mp hb).1)
  rw [he] at hp
  simp only [sum_add_distrib, mul_sum] at hs hp ⊢
  linarith

theorem unremoved_part_owner_clean {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) {c : K.C}
    {q : V} (hq : q ∈ K.part c.val) (hkeep : q ∉ structuralCoreDeletion K Δ k) :
    CleanCoreAt G K.C (goodCores K Δ k) c := by
  have hcL : c.val ∉ structuralCoreLabels K Δ k := by
    intro hh
    exact hkeep (mem_union_right _ (mem_biUnion.mpr ⟨c.val, hh, hq⟩))
  have hcKeep : c.val ∉ structuralCoreDeletion K Δ k := by
    intro hh
    exact hcL ((ownedCoreDeletion_core_iff K _ (structuralCoreLabels_subset K Δ k) c.property).mp hh)
  exact retained_structural_core_clean K Δ k c hcKeep

/-- Every retained external vertex has a unique core neighbour in the
original graph, including core vertices that have already been deleted. -/
theorem preMatching_unique_core_neighbor {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hΔ : MaxDegreeLE G Δ) {c : K.C} {q b : V} (hq : q ∈ K.part c.val)
    (hkeep : q ∉ preMatchingDeletion K Δ k) (hb : b ∈ K.C) (ha : G.Adj b q) : b = c.val := by
  classical
  by_contra hbc
  have hqs : q ∉ structuralCoreDeletion K Δ k := fun hh => hkeep (mem_union_left _ hh)
  have hc := unremoved_part_owner_clean K Δ k hq hqs
  have hdel := foreign_clean_block_deleted K Δ k hΔ hc hb hq hbc ha
  exact hkeep (mem_union_right _ (hdel (part_subset_fullBlock K c.val hq)))

theorem preMatching_outside_owner_unique {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hΔ : MaxDegreeLE G Δ) {q : V} (hq : q ∈ K.Q) (hkeep : q ∉ preMatchingDeletion K Δ k) :
    ∃ c ∈ K.C, q ∈ K.part c ∧ ∀ b ∈ K.C, G.Adj b q → b = c := by
  obtain ⟨c, hc, hqc⟩ := exists_part_owner K hq
  exact ⟨c, hc, hqc, fun b hb ha => preMatching_unique_core_neighbor K Δ k hΔ (c := ⟨c, hc⟩) hqc hkeep hb ha⟩

theorem clean_core_retained_structural {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) {c : K.C}
    (hc : CleanCoreAt G K.C (goodCores K Δ k) c) : c.val ∉ structuralCoreDeletion K Δ k := by
  classical
  intro hh
  have hL := (ownedCoreDeletion_core_iff K _ (structuralCoreLabels_subset K Δ k) c.property).mp hh
  rcases mem_union.mp hL with hB | hN
  · exact (mem_sdiff.mp (hc.1 c (SimpleGraph.Reachable.refl c))).2 hB
  · exact (mem_filter.mp hN).2 ⟨c.property, hc⟩

theorem clean_fullBlock_disjoint_structural {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) {c : K.C}
    (hc : CleanCoreAt G K.C (goodCores K Δ k) c) : Disjoint (fullBlock K c.val) (structuralCoreDeletion K Δ k) := by
  classical
  have hcKeep := clean_core_retained_structural K Δ k hc
  apply disjoint_left.mpr
  intro x hx hxD
  rcases mem_union.mp hx with hxC | hxP
  · have xC : x ∈ K.C := closedWithin_subset c.property hxC
    have hxR := (clean_reachable_iff_closed G K.C _ hc ⟨x, xC⟩).mpr hxC
    exact retained_original_component_preserved K Δ k hcKeep hxR hxD
  · obtain ⟨d, hd, hxd⟩ := mem_biUnion.mp hxP
    have dC : d ∈ K.C := closedWithin_subset c.property hd
    have hdR := (clean_reachable_iff_closed G K.C _ hc ⟨d, dC⟩).mpr hd
    have hdKeep := retained_original_component_preserved K Δ k hcKeep hdR
    exact disjoint_left.mp (retained_structural_parts_preserved K Δ k dC hdKeep) hxd hxD

theorem pollution_meets_clean_block_deleted {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) {c : K.C}
    (hc : CleanCoreAt G K.C (goodCores K Δ k) c)
    (hmeet : (fullBlock K c.val ∩ pollutionDeletion K Δ k).Nonempty) :
    fullBlock K c.val ⊆ pollutionDeletion K Δ k := by
  classical
  obtain ⟨x, hx⟩ := hmeet
  obtain ⟨b, hb, hxb⟩ := mem_biUnion.mp (mem_inter.mp hx).2
  obtain ⟨q, hq, hxq⟩ := mem_biUnion.mp hxb
  rcases pollutionBlock_cases K Δ k q with he | ⟨d, hd, he⟩
  · rw [he] at hxq
    exact (notMem_empty _ hxq).elim
  · have hm : (fullBlock K c.val ∩ fullBlock K d.val).Nonempty :=
      ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, by rwa [← he]⟩⟩
    have hblocks := clean_fullBlocks_meet_eq K Δ k hc hd hm
    intro y hy
    exact mem_biUnion.mpr ⟨b, hb, mem_biUnion.mpr ⟨q, hq, by rwa [he, ← hblocks]⟩⟩

theorem retained_clean_fullBlock_intact {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) {c : K.C}
    (hc : CleanCoreAt G K.C (goodCores K Δ k) c) {x : V}
    (hx : x ∈ fullBlock K c.val) (hkeep : x ∉ preMatchingDeletion K Δ k) :
    Disjoint (fullBlock K c.val) (preMatchingDeletion K Δ k) := by
  classical
  apply disjoint_left.mpr
  intro y hy hyD
  rcases mem_union.mp hyD with hyS | hyP
  · exact disjoint_left.mp (clean_fullBlock_disjoint_structural K Δ k hc) hy hyS
  · have hall := pollution_meets_clean_block_deleted K Δ k hc ⟨y, mem_inter.mpr ⟨hy, hyP⟩⟩
    exact hkeep (mem_union_right _ (hall hx))

theorem preMatching_core_neighbors_singleton {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hΔ : MaxDegreeLE G Δ) {q : V} (hq : q ∈ K.Q) (hkeep : q ∉ preMatchingDeletion K Δ k) :
    ∃ c ∈ K.C, neighbors G K.C q = {c} := by
  classical
  obtain ⟨c, hc, hqc, hu⟩ := preMatching_outside_owner_unique K Δ k hΔ hq hkeep
  refine ⟨c, hc, ?_⟩
  ext b
  simp only [neighbors, mem_filter, mem_singleton]
  constructor
  · rintro ⟨hb, hqb⟩
    exact hu b hb hqb.symm
  · intro hbc
    subst b
    exact ⟨hc, (K.part_adj c hc q hqc).symm⟩

theorem preMatching_remaining_fullBlock {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    {q : V} (hq : q ∈ K.Q) (hkeep : q ∉ preMatchingDeletion K Δ k) :
    ∃ c : K.C, CleanCoreAt G K.C (goodCores K Δ k) c ∧ q ∈ K.part c.val ∧
      Disjoint (fullBlock K c.val) (preMatchingDeletion K Δ k) := by
  obtain ⟨c, hc, hqc⟩ := exists_part_owner K hq
  have hqs : q ∉ structuralCoreDeletion K Δ k := fun hh => hkeep (mem_union_left _ hh)
  have hclean := unremoved_part_owner_clean K Δ k (c := ⟨c, hc⟩) hqc hqs
  exact ⟨⟨c, hc⟩, hclean, hqc,
    retained_clean_fullBlock_intact K Δ k hclean (part_subset_fullBlock K c hqc) hkeep⟩

end DirectionA
