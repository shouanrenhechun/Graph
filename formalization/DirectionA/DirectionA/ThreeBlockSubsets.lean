import DirectionA.PrefixBernoulli

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def threeBlockFiber (C U W : Finset V) (i j l : ℕ) : Finset (Finset V) := by
  classical exact (C ∪ U ∪ W).powerset.filter fun S =>
    (S ∩ C).card = i ∧ (S ∩ U).card = j ∧ (S ∩ W).card = l

theorem mem_threeBlockFiber (C U W S : Finset V) (i j l : ℕ) :
    S ∈ threeBlockFiber C U W i j l ↔
      S ⊆ C ∪ U ∪ W ∧ (S ∩ C).card = i ∧ (S ∩ U).card = j ∧ (S ∩ W).card = l := by
  classical simp only [threeBlockFiber, mem_filter, mem_powerset]

theorem three_block_reconstruct (C U W S : Finset V) (hS : S ⊆ C ∪ U ∪ W) :
    S ∩ C ∪ S ∩ U ∪ S ∩ W = S := by
  rw [← inter_union_distrib_left, ← inter_union_distrib_left, inter_eq_left.mpr hS]

theorem triple_union_inter_first (C X Y Z : Finset V) (hX : X ⊆ C)
    (hY : Disjoint Y C) (hZ : Disjoint Z C) : (X ∪ Y ∪ Z) ∩ C = X := by
  rw [union_inter_distrib_right, union_inter_distrib_right, inter_eq_left.mpr hX,
    disjoint_iff_inter_eq_empty.mp hY, disjoint_iff_inter_eq_empty.mp hZ]
  simp

theorem threeBlockFiber_card (C U W : Finset V)
    (hCU : Disjoint C U) (hCW : Disjoint C W) (hUW : Disjoint U W) (i j l : ℕ) :
    (threeBlockFiber C U W i j l).card = C.card.choose i * (U.card.choose j * W.card.choose l) := by
  classical
  let P := C.powersetCard i ×ˢ (U.powersetCard j ×ˢ W.powersetCard l)
  have hleft (X Y Z : Finset V) (hX : X ⊆ C) (hY : Y ⊆ U) (hZ : Z ⊆ W) :
      (X ∪ Y ∪ Z) ∩ C = X :=
    triple_union_inter_first C X Y Z hX (hCU.symm.mono_left hY) (hCW.symm.mono_left hZ)
  have hmiddle (X Y Z : Finset V) (hX : X ⊆ C) (hY : Y ⊆ U) (hZ : Z ⊆ W) :
      (X ∪ Y ∪ Z) ∩ U = Y := by
    rw [union_comm X Y]
    exact triple_union_inter_first U Y X Z hY (hCU.mono_left hX) (hUW.symm.mono_left hZ)
  have hright (X Y Z : Finset V) (hX : X ⊆ C) (hY : Y ⊆ U) (hZ : Z ⊆ W) :
      (X ∪ Y ∪ Z) ∩ W = Z := by
    rw [union_comm (X ∪ Y) Z]
    have he : Z ∪ (X ∪ Y) = Z ∪ X ∪ Y := (union_assoc Z X Y).symm
    rw [he]
    exact triple_union_inter_first W Z X Y hZ (hCW.mono_left hX) (hUW.mono_left hY)
  have hc : (threeBlockFiber C U W i j l).card = P.card := by
    apply card_bij' (fun S _ => (S ∩ C, S ∩ U, S ∩ W)) (fun p _ => p.1 ∪ p.2.1 ∪ p.2.2)
    · intro S hS
      obtain ⟨_, hi, hj, hl⟩ := (mem_threeBlockFiber C U W S i j l).mp hS
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hi⟩,
        mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hj⟩,
          mem_powersetCard.mpr ⟨inter_subset_right, hl⟩⟩⟩
    · intro p hp
      obtain ⟨hpX, hpYZ⟩ := mem_product.mp hp
      obtain ⟨hpY, hpZ⟩ := mem_product.mp hpYZ
      obtain ⟨hX, hi⟩ := mem_powersetCard.mp hpX
      obtain ⟨hY, hj⟩ := mem_powersetCard.mp hpY
      obtain ⟨hZ, hl⟩ := mem_powersetCard.mp hpZ
      apply (mem_threeBlockFiber C U W _ i j l).mpr
      refine ⟨union_subset (union_subset (hX.trans (subset_union_left.trans subset_union_left))
        (hY.trans (subset_union_right.trans subset_union_left))) (hZ.trans subset_union_right), ?_⟩
      rw [hleft _ _ _ hX hY hZ, hmiddle _ _ _ hX hY hZ, hright _ _ _ hX hY hZ]
      exact ⟨hi, hj, hl⟩
    · intro S hS
      exact three_block_reconstruct C U W S ((mem_threeBlockFiber C U W S i j l).mp hS).1
    · intro p hp
      obtain ⟨hpX, hpYZ⟩ := mem_product.mp hp
      obtain ⟨hpY, hpZ⟩ := mem_product.mp hpYZ
      have hX := (mem_powersetCard.mp hpX).1
      have hY := (mem_powersetCard.mp hpY).1
      have hZ := (mem_powersetCard.mp hpZ).1
      simp only [hleft _ _ _ hX hY hZ, hmiddle _ _ _ hX hY hZ, hright _ _ _ hX hY hZ]
  rw [hc]
  simp only [P, card_product, card_powersetCard]

theorem threeBlockFiber_subset_card (C U W S : Finset V)
    (hCU : Disjoint C U) (hCW : Disjoint C W) (hUW : Disjoint U W)
    (i j l : ℕ) (hS : S ∈ threeBlockFiber C U W i j l) : S.card = i + j + l := by
  obtain ⟨hsub, hi, hj, hl⟩ := (mem_threeBlockFiber C U W S i j l).mp hS
  have h₁ : Disjoint (S ∩ C) (S ∩ U) := hCU.mono inter_subset_right inter_subset_right
  have h₂ : Disjoint (S ∩ C) (S ∩ W) := hCW.mono inter_subset_right inter_subset_right
  have h₃ : Disjoint (S ∩ U) (S ∩ W) := hUW.mono inter_subset_right inter_subset_right
  have h₄ : Disjoint (S ∩ C ∪ S ∩ U) (S ∩ W) := Finset.disjoint_union_left.mpr ⟨h₂, h₃⟩
  calc
    S.card = (S ∩ C ∪ S ∩ U ∪ S ∩ W).card := congrArg Finset.card (three_block_reconstruct C U W S hsub).symm
    _ = i + j + l := by rw [card_union_of_disjoint h₄, card_union_of_disjoint h₁, hi, hj, hl]

end DirectionA
