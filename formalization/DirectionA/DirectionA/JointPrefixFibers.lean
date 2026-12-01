import DirectionA.ThreeBlockSubsets

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

def jointPrefixIndices (c u v k : ℕ) : Finset ℕ :=
  (range (c + 1)).filter fun i => i ≤ k ∧ k - i ≤ u ∧ k - i ≤ v

theorem mem_jointPrefixIndices (c u v k i : ℕ) :
    i ∈ jointPrefixIndices c u v k ↔ i ≤ c ∧ i ≤ k ∧ k - i ≤ u ∧ k - i ≤ v := by
  simp only [jointPrefixIndices, mem_filter, mem_range]
  omega

noncomputable def jointPrefixSubsets (A B : Finset V) (k : ℕ) : Finset (Finset V) := by
  classical exact (A ∪ B).powerset.filter fun S => (S ∩ A).card = k ∧ (S ∩ B).card = k

noncomputable def jointPrefixFiber (A B : Finset V) (k i : ℕ) : Finset (Finset V) := by
  classical exact (jointPrefixSubsets A B k).filter fun S => (S ∩ (A ∩ B)).card = i

theorem mem_jointPrefixSubsets (A B S : Finset V) (k : ℕ) :
    S ∈ jointPrefixSubsets A B k ↔ S ⊆ A ∪ B ∧ (S ∩ A).card = k ∧ (S ∩ B).card = k := by
  classical simp only [jointPrefixSubsets, mem_filter, mem_powerset]

theorem mem_jointPrefixFiber (A B S : Finset V) (k i : ℕ) :
    S ∈ jointPrefixFiber A B k i ↔
      S ⊆ A ∪ B ∧ (S ∩ A).card = k ∧ (S ∩ B).card = k ∧ (S ∩ (A ∩ B)).card = i := by
  classical
  simp only [jointPrefixFiber, mem_filter, mem_jointPrefixSubsets]
  tauto

theorem joint_blocks_disjoint (A B : Finset V) :
    Disjoint (A ∩ B) (A \ B) ∧ Disjoint (A ∩ B) (B \ A) ∧ Disjoint (A \ B) (B \ A) := by
  refine ⟨(disjoint_sdiff_inter A B).symm, ?_, ?_⟩
  · rw [inter_comm A B]
    exact (disjoint_sdiff_inter B A).symm
  · apply disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1

theorem joint_blocks_union (A B : Finset V) : (A ∩ B) ∪ (A \ B) ∪ (B \ A) = A ∪ B := by
  ext x
  simp only [mem_union, mem_inter, mem_sdiff]
  tauto

theorem intersection_card_split (S A B : Finset V) :
    (S ∩ A).card = (S ∩ (A ∩ B)).card + (S ∩ (A \ B)).card := by
  have hh := card_sdiff_add_card_inter (S ∩ A) B
  rw [inter_sdiff_assoc, inter_assoc] at hh
  omega

/-- Fixing the shared count makes the two private counts equal to k-i.
The i<=k guard is essential because subtraction is in the natural numbers. -/
theorem jointPrefixFiber_eq_threeBlock (A B : Finset V) (k i : ℕ) (hi : i ≤ k) :
    jointPrefixFiber A B k i = threeBlockFiber (A ∩ B) (A \ B) (B \ A) i (k - i) (k - i) := by
  ext S
  rw [mem_jointPrefixFiber, mem_threeBlockFiber, joint_blocks_union]
  have h₁ := intersection_card_split S A B
  have h₂ := intersection_card_split S B A
  rw [inter_comm B A] at h₂
  constructor
  · rintro ⟨hsub, hA, hB, hC⟩
    exact ⟨hsub, hC, by omega, by omega⟩
  · rintro ⟨hsub, hC, hU, hW⟩
    exact ⟨hsub, by omega, by omega, hC⟩

theorem jointPrefixFiber_card (A B : Finset V) (k i : ℕ) (hi : i ≤ k) :
    (jointPrefixFiber A B k i).card = (A ∩ B).card.choose i *
      ((A \ B).card.choose (k - i) * (B \ A).card.choose (k - i)) := by
  rw [jointPrefixFiber_eq_threeBlock A B k i hi]
  have hd := joint_blocks_disjoint A B
  exact threeBlockFiber_card _ _ _ hd.1 hd.2.1 hd.2.2 _ _ _

theorem jointPrefixSubsets_index (A B S : Finset V) (k : ℕ) (hS : S ∈ jointPrefixSubsets A B k) :
    (S ∩ (A ∩ B)).card ∈ jointPrefixIndices (A ∩ B).card (A \ B).card (B \ A).card k := by
  obtain ⟨_, hA, hB⟩ := (mem_jointPrefixSubsets A B S k).mp hS
  have h₁ := intersection_card_split S A B
  have h₂ := intersection_card_split S B A
  rw [inter_comm B A] at h₂
  have hc := card_le_card (inter_subset_right : S ∩ (A ∩ B) ⊆ A ∩ B)
  have hu := card_le_card (inter_subset_right : S ∩ (A \ B) ⊆ A \ B)
  have hv := card_le_card (inter_subset_right : S ∩ (B \ A) ⊆ B \ A)
  apply (mem_jointPrefixIndices _ _ _ _ _).mpr
  omega

theorem jointPrefixFiber_subset_card (A B S : Finset V) (k i : ℕ) (hi : i ≤ k)
    (hS : S ∈ jointPrefixFiber A B k i) : S.card = 2 * k - i := by
  rw [jointPrefixFiber_eq_threeBlock A B k i hi] at hS
  have hd := joint_blocks_disjoint A B
  have hh := threeBlockFiber_subset_card _ _ _ S hd.1 hd.2.1 hd.2.2 i (k - i) (k - i) hS
  omega

theorem jointPrefixIndices_degree (A B : Finset V) (k i : ℕ)
    (hi : i ∈ jointPrefixIndices (A ∩ B).card (A \ B).card (B \ A).card k) :
    2 * k - i ≤ (A ∪ B).card := by
  have hd := joint_blocks_disjoint A B
  have hc : (A ∪ B).card = (A ∩ B).card + (A \ B).card + (B \ A).card := by
    rw [← joint_blocks_union, card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd.2.1, hd.2.2⟩),
      card_union_of_disjoint hd.1]
  have hh := (mem_jointPrefixIndices _ _ _ _ _).mp hi
  omega

end DirectionA
