import DirectionA.CleanBlockBounds

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def pollutionBlock {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) (q : V) : Finset V := by
  classical exact if hq : q ∈ K.Q then
    if CleanCoreAt G K.C (goodCores K Δ k) (partOwner K ⟨q, hq⟩) then
      fullBlock K (partOwner K ⟨q, hq⟩).val else ∅ else ∅

theorem pollutionBlock_cases {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) (q : V) :
    pollutionBlock K Δ k q = ∅ ∨ ∃ c : K.C, CleanCoreAt G K.C (goodCores K Δ k) c ∧
      pollutionBlock K Δ k q = fullBlock K c.val := by
  classical
  by_cases hq : q ∈ K.Q
  · by_cases hc : CleanCoreAt G K.C (goodCores K Δ k) (partOwner K ⟨q, hq⟩)
    · exact Or.inr ⟨partOwner K ⟨q, hq⟩, hc, by simp only [pollutionBlock, dif_pos hq, ite_eq_left hc]⟩
    · exact Or.inl (by simp only [pollutionBlock, dif_pos hq, ite_eq_right hc])
  · exact Or.inl (by simp only [pollutionBlock, dif_neg hq])

theorem pollutionBlock_of_part {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) {c : K.C}
    (hc : CleanCoreAt G K.C (goodCores K Δ k) c) {q : V} (hq : q ∈ K.part c.val) :
    pollutionBlock K Δ k q = fullBlock K c.val := by
  classical
  have hqQ := K.part_subset c.val c.property hq
  have ho : partOwner K ⟨q, hqQ⟩ = c := Subtype.ext (partOwner_eq K c.property hq)
  have hco : CleanCoreAt G K.C (goodCores K Δ k) (partOwner K ⟨q, hqQ⟩) := by rw [ho]; exact hc
  unfold pollutionBlock
  rw [dif_pos hqQ, ite_eq_left hco]
  exact congrArg (fun z : K.C => fullBlock K z.val) ho

theorem pollutionBlock_card_bound {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) (q : V) :
    (pollutionBlock K Δ k q).card ≤ maximumGoodBlockSize Δ k := by
  rcases pollutionBlock_cases K Δ k q with he | ⟨c, hc, he⟩
  · rw [he]; exact Nat.zero_le _
  · rw [he]; exact clean_fullBlock_card_bound K Δ k hc

noncomputable def pollutionDeletion {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) : Finset V :=
  (badCores K Δ k).biUnion fun b => (extraOutside K b).biUnion (pollutionBlock K Δ k)

theorem pollutionDeletion_card_bound {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hΔ : MaxDegreeLE G Δ) :
    (pollutionDeletion K Δ k).card ≤ maximumGoodBlockSize Δ k *
      ∑ b ∈ badCores K Δ k, (Δ - degreeIn G K.C b - (K.part b).card) := by
  classical
  calc
    _ ≤ ∑ b ∈ badCores K Δ k, ((extraOutside K b).biUnion (pollutionBlock K Δ k)).card := card_biUnion_le
    _ ≤ ∑ b ∈ badCores K Δ k, ∑ q ∈ extraOutside K b, (pollutionBlock K Δ k q).card := by
      apply sum_le_sum
      intro b hb
      exact card_biUnion_le
    _ ≤ ∑ b ∈ badCores K Δ k, ∑ _q ∈ extraOutside K b, maximumGoodBlockSize Δ k := by
      apply sum_le_sum
      intro b hb
      exact sum_le_sum (fun q hq => pollutionBlock_card_bound K Δ k q)
    _ = ∑ b ∈ badCores K Δ k, ((extraOutside K b).card * maximumGoodBlockSize Δ k) := by simp
    _ ≤ ∑ b ∈ badCores K Δ k, ((Δ - degreeIn G K.C b - (K.part b).card) * maximumGoodBlockSize Δ k) := by
      apply sum_le_sum
      intro b hb
      exact Nat.mul_le_mul_right _ (extraOutside_card_bound K Δ hΔ (mem_filter.mp hb).1)
    _ = _ := by simp only [mul_sum, Nat.mul_comm]

/-- One foreign bad-core adjacency deletes the complete original clean block
of its assigned owner, never an arbitrary fragment of that block. -/
theorem foreign_clean_block_deleted {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hΔ : MaxDegreeLE G Δ) {c : K.C} (hc : CleanCoreAt G K.C (goodCores K Δ k) c)
    {b q : V} (hb : b ∈ K.C) (hq : q ∈ K.part c.val) (hbc : b ≠ c.val) (ha : G.Adj b q) :
    fullBlock K c.val ⊆ pollutionDeletion K Δ k := by
  classical
  have hbB := foreign_core_is_bad K Δ k hΔ c.property hb hq hbc ha
  have hqE := foreign_part_mem_extraOutside K c.property hb hq hbc ha
  intro x hx
  apply mem_biUnion.mpr
  refine ⟨b, hbB, mem_biUnion.mpr ⟨q, hqE, ?_⟩⟩
  rwa [pollutionBlock_of_part K Δ k hc hq]

end DirectionA
