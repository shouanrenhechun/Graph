import DirectionA.OrdinaryDeficit

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def allocationBlocks {G : SimpleGraph V} (K : Allocation G) (T : Finset V) : Finset V :=
  T ∪ T.biUnion K.part

/-- Any selected collection of whole allocation blocks inherits the ordinary
domination lower bound of its actual minimum core, without a degree or equality
assumption. Edges between the selected and omitted blocks are allowed. -/
theorem minimum_core_block_replacement_lower {G : SimpleGraph V} (K : Allocation G)
    (hK : IsMinimumDominatingCore G K.C) (T : Finset V) (hTC : T ⊆ K.C)
    (D : Finset {x // x ∈ (allocationBlocks K T : Set V)})
    (hD : Dominates (G.induce (allocationBlocks K T : Set V)) D) :
    T.card ≤ D.card := by
  let W := allocationBlocks K T
  let S := K.C \ T
  let B : Finset V := D.image Subtype.val ∪ S
  have hdom : Dominates G B := by
    intro v hvB
    by_cases hvW : v ∈ W
    · have hn : (⟨v,hvW⟩ : {x // x ∈ (W : Set V)}) ∉ D := by
        intro hvD
        exact hvB (mem_union_left _ (mem_image.mpr ⟨⟨v,hvW⟩,hvD,rfl⟩))
      obtain ⟨w,hw,hwv⟩ := hD ⟨v,hvW⟩ hn
      exact ⟨w.val,mem_union_left _ (mem_image.mpr ⟨w,hw,rfl⟩),hwv⟩
    · have hvCQ : v ∈ K.C ∪ K.Q := by rw [K.union_eq]; exact mem_univ _
      rcases mem_union.mp hvCQ with hvC | hvQ
      · have hvT : v ∉ T := fun ht => hvW (mem_union_left _ ht)
        exact (hvB (mem_union_right _ (mem_sdiff.mpr ⟨hvC,hvT⟩))).elim
      · obtain ⟨c,hc,hvc⟩ := exists_part_owner K hvQ
        have hcT : c ∉ T := fun ht =>
          hvW (mem_union_right _ (mem_biUnion.mpr ⟨c,ht,hvc⟩))
        exact ⟨c,mem_union_right _ (mem_sdiff.mpr ⟨hc,hcT⟩),K.part_adj c hc v hvc⟩
  have hmin := hK.2 B hdom
  have hcard : S.card + T.card = K.C.card := card_sdiff_add_card_eq_card hTC
  have hB : B.card ≤ D.card + S.card := by
    have hh := card_union_le (D.image Subtype.val) S
    rw [card_image_of_injective _ Subtype.val_injective] at hh
    exact hh
  omega

theorem minimum_core_single_part_replacement {G : SimpleGraph V} (K : Allocation G)
    (hK : IsMinimumDominatingCore G K.C)
    (D : Finset {x // x ∈ (criticalZeroVertices K : Set V)})
    (hD : Dominates (G.induce (criticalZeroVertices K : Set V)) D) :
    (criticalZeroCore K).card ≤ D.card :=
  minimum_core_block_replacement_lower K hK (criticalZeroCore K) (filter_subset _ _) D hD

theorem minimum_core_single_part_half_lower {G : SimpleGraph V} (K : Allocation G)
    (hK : IsMinimumDominatingCore G K.C) :
    ∀ D : Finset {x // x ∈ (criticalZeroVertices K : Set V)},
      Dominates (G.induce (criticalZeroVertices K : Set V)) D →
      Fintype.card {x // x ∈ (criticalZeroVertices K : Set V)} ≤ 2*D.card := by
  intro D hD
  have hl := minimum_core_single_part_replacement K hK D hD
  have hc : Fintype.card {x // x ∈ (criticalZeroVertices K : Set V)} =
      2*(criticalZeroCore K).card := by simpa using critical_zero_card K
  rw [hc]
  omega

end DirectionA
