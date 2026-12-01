import DirectionA.OutsideMaximalMatching

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def remainingOutside {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) : Finset V :=
  K.Q \ preMatchingDeletion K Δ k

noncomputable def matchingBlockDeletion {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (M : Finset (V × V)) : Finset V := (matchingEndpoints M).biUnion (pollutionBlock K Δ k)

noncomputable def matchingStageDeletion {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (M : Finset (V × V)) : Finset V := preMatchingDeletion K Δ k ∪ matchingBlockDeletion K Δ k M

theorem matchingBlockDeletion_card_bound {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (M : Finset (V × V)) : (matchingBlockDeletion K Δ k M).card ≤ 2 * maximumGoodBlockSize Δ k * M.card := by
  classical
  have hu := card_biUnion_le (s := matchingEndpoints M) (t := pollutionBlock K Δ k)
  have hs : (∑ q ∈ matchingEndpoints M, (pollutionBlock K Δ k q).card) ≤
      ∑ _q ∈ matchingEndpoints M, maximumGoodBlockSize Δ k :=
    sum_le_sum (fun q hq => pollutionBlock_card_bound K Δ k q)
  have he := matchingEndpoints_card_bound M
  have hm := Nat.mul_le_mul_left (maximumGoodBlockSize Δ k) he
  simp only [sum_const, Nat.nsmul_eq_mul] at hs
  change (matchingBlockDeletion K Δ k M).card ≤ _ at hu
  nlinarith

theorem matching_endpoint_deleted {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) (M : Finset (V × V))
    (hR : ∀ e ∈ M, e.1 ∈ remainingOutside K Δ k ∧ e.2 ∈ remainingOutside K Δ k)
    {q : V} (hq : q ∈ matchingEndpoints M) : q ∈ matchingBlockDeletion K Δ k M := by
  classical
  obtain ⟨e, he, hqe⟩ := mem_biUnion.mp hq
  have hqR : q ∈ remainingOutside K Δ k := by
    simp only [mem_insert, mem_singleton] at hqe
    rcases hqe with hq₁ | hq₂
    · rw [hq₁]; exact (hR e he).1
    · rw [hq₂]; exact (hR e he).2
  have hqQ := (mem_sdiff.mp hqR).1
  have hkeep := (mem_sdiff.mp hqR).2
  obtain ⟨c, hc, hqc, hwhole⟩ := preMatching_remaining_fullBlock K Δ k hqQ hkeep
  refine mem_biUnion.mpr ⟨q, hq, ?_⟩
  rw [pollutionBlock_of_part K Δ k hc hqc]
  exact part_subset_fullBlock K c.val hqc

theorem matchingStage_outside_independent {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (M : Finset (V × V))
    (hR : ∀ e ∈ M, e.1 ∈ remainingOutside K Δ k ∧ e.2 ∈ remainingOutside K Δ k)
    (hmax : ∀ x ∈ remainingOutside K Δ k, ∀ y ∈ remainingOutside K Δ k,
      G.Adj x y → x ∈ matchingEndpoints M ∨ y ∈ matchingEndpoints M) :
    ∀ x ∈ K.Q, x ∉ matchingStageDeletion K Δ k M →
      ∀ y ∈ K.Q, y ∉ matchingStageDeletion K Δ k M → ¬ G.Adj x y := by
  intro x hx hxKeep y hy hyKeep ha
  have hxR : x ∈ remainingOutside K Δ k := mem_sdiff.mpr ⟨hx, fun hh => hxKeep (mem_union_left _ hh)⟩
  have hyR : y ∈ remainingOutside K Δ k := mem_sdiff.mpr ⟨hy, fun hh => hyKeep (mem_union_left _ hh)⟩
  rcases hmax x hxR y hyR ha with hm | hm
  · exact hxKeep (mem_union_right _ (matching_endpoint_deleted K Δ k M hR hm))
  · exact hyKeep (mem_union_right _ (matching_endpoint_deleted K Δ k M hR hm))

theorem matching_meets_clean_block_deleted {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (M : Finset (V × V)) {c : K.C} (hc : CleanCoreAt G K.C (goodCores K Δ k) c)
    (hmeet : (fullBlock K c.val ∩ matchingBlockDeletion K Δ k M).Nonempty) :
    fullBlock K c.val ⊆ matchingBlockDeletion K Δ k M := by
  classical
  obtain ⟨x, hx⟩ := hmeet
  obtain ⟨q, hq, hxq⟩ := mem_biUnion.mp (mem_inter.mp hx).2
  rcases pollutionBlock_cases K Δ k q with he | ⟨d, hd, he⟩
  · rw [he] at hxq
    exact (notMem_empty _ hxq).elim
  · have hm : (fullBlock K c.val ∩ fullBlock K d.val).Nonempty :=
      ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, by rwa [← he]⟩⟩
    have hblocks := clean_fullBlocks_meet_eq K Δ k hc hd hm
    intro y hy
    exact mem_biUnion.mpr ⟨q, hq, by rwa [he, ← hblocks]⟩

theorem matchingStage_clean_fullBlock_intact {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (M : Finset (V × V)) {c : K.C} (hc : CleanCoreAt G K.C (goodCores K Δ k) c)
    {x : V} (hx : x ∈ fullBlock K c.val) (hkeep : x ∉ matchingStageDeletion K Δ k M) :
    Disjoint (fullBlock K c.val) (matchingStageDeletion K Δ k M) := by
  classical
  have hxPre : x ∉ preMatchingDeletion K Δ k := fun hh => hkeep (mem_union_left _ hh)
  have hpre := retained_clean_fullBlock_intact K Δ k hc hx hxPre
  apply disjoint_left.mpr
  intro y hy hyD
  rcases mem_union.mp hyD with hyP | hyM
  · exact disjoint_left.mp hpre hy hyP
  · have hall := matching_meets_clean_block_deleted K Δ k M hc ⟨y, mem_inter.mpr ⟨hy, hyM⟩⟩
    exact hkeep (mem_union_right _ (hall hx))

theorem matchingStage_remaining_fullBlock {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (M : Finset (V × V)) {x : V} (hkeep : x ∉ matchingStageDeletion K Δ k M) :
    ∃ c : K.C, CleanCoreAt G K.C (goodCores K Δ k) c ∧ x ∈ fullBlock K c.val ∧
      Disjoint (fullBlock K c.val) (matchingStageDeletion K Δ k M) := by
  classical
  have hxPre : x ∉ preMatchingDeletion K Δ k := fun hh => hkeep (mem_union_left _ hh)
  have hxCQ : x ∈ K.C ∪ K.Q := by rw [K.union_eq]; exact mem_univ _
  rcases mem_union.mp hxCQ with hxC | hxQ
  · have hxS : x ∉ structuralCoreDeletion K Δ k := fun hh => hxPre (mem_union_left _ hh)
    have hc := retained_structural_core_clean K Δ k ⟨x, hxC⟩ hxS
    have hxB : x ∈ fullBlock K x := mem_union_left _ (mem_insert_self _ _)
    exact ⟨⟨x, hxC⟩, hc, hxB, matchingStage_clean_fullBlock_intact K Δ k M hc hxB hkeep⟩
  · obtain ⟨c, hc, hqc, hwhole⟩ := preMatching_remaining_fullBlock K Δ k hxQ hxPre
    have hxB := part_subset_fullBlock K c.val hqc
    exact ⟨c, hc, hxB, matchingStage_clean_fullBlock_intact K Δ k M hc hxB hkeep⟩

theorem matching_stage_deletion_bound {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ) (M : Finset (V × V)) :
    ((matchingStageDeletion K Δ k M).card : ℝ) ≤
      (∑ b ∈ badCores K Δ k, (((K.part b).card : ℝ) + 1 +
        (goodSizeCap Δ k : ℝ) * goodDegreeBound Δ k * degreeIn G K.C b +
        (maximumGoodBlockSize Δ k : ℝ) * ((Δ : ℝ) - degreeIn G K.C b - (K.part b).card))) +
      32 * (Δ : ℝ)^6 * selectionGap K k + 2 * maximumGoodBlockSize Δ k * M.card := by
  have hp := preMatching_deletion_bound K Δ k hlarge hΔ
  have hm : ((matchingBlockDeletion K Δ k M).card : ℝ) ≤
      2 * maximumGoodBlockSize Δ k * M.card := by exact_mod_cast matchingBlockDeletion_card_bound K Δ k M
  have hc : ((matchingStageDeletion K Δ k M).card : ℝ) ≤
      (preMatchingDeletion K Δ k).card + (matchingBlockDeletion K Δ k M).card := by
    exact_mod_cast card_union_le (preMatchingDeletion K Δ k) (matchingBlockDeletion K Δ k M)
  linarith

end DirectionA
