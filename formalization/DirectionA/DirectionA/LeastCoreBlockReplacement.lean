import DirectionA.SixVertexModels

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An independent dominating replacement for an isolated core block containing
an edge must use more vertices, or ordinary core size/edge minimality is violated. -/
theorem least_core_closed_block_independent_lower (G : SimpleGraph V) (C T W : Finset V)
    (hC : IsLeastEdgeMinimumCore G C) (hTC : T ⊆ C) (hTW : T ⊆ W)
    (hCW : ∀ v ∈ C, v ∈ W → v ∈ T)
    (hclosed : ∀ x ∈ W, ∀ y, G.Adj x y → y ∈ W)
    {u v : V} (hu : u ∈ T) (hv : v ∈ T) (huv : G.Adj u v)
    (D : Finset {x // x ∈ (W : Set V)}) (hD : Dominates (G.induce (W : Set V)) D)
    (hind : ∀ x ∈ D, ∀ y ∈ D, ¬ G.Adj x.val y.val) : T.card < D.card := by
  by_contra hn
  have hcardD : D.card ≤ T.card := by omega
  let A := C \ T
  let L := D.image Subtype.val
  let N := A ∪ L
  have hLW : L ⊆ W := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact z.property
  have hAout : ∀ a ∈ A, a ∉ W := by
    intro a ha haw
    exact (mem_sdiff.mp ha).2 (hCW a (mem_sdiff.mp ha).1 haw)
  have hLA : ∀ x ∈ L, ∀ a ∈ A, ¬ G.Adj x a := by
    intro x hx a ha hxa
    exact hAout a ha (hclosed x (hLW hx) a hxa)
  have hLL : ∀ x ∈ L, ∀ y ∈ L, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
    exact hind p hp q hq hxy
  have hdom : Dominates G N := by
    intro x hxN
    by_cases hxW : x ∈ W
    · have hxD : (⟨x,hxW⟩ : {z // z ∈ (W : Set V)}) ∉ D := by
        intro hh
        exact hxN (mem_union_right _ (mem_image.mpr ⟨⟨x,hxW⟩,hh,rfl⟩))
      obtain ⟨z,hz,hzx⟩ := hD ⟨x,hxW⟩ hxD
      exact ⟨z.val,mem_union_right _ (mem_image.mpr ⟨z,hz,rfl⟩),hzx⟩
    · have hxC : x ∉ C := by
        intro hh
        exact hxN (mem_union_left _ (mem_sdiff.mpr ⟨hh,fun h => hxW (hTW h)⟩))
      obtain ⟨c,hc,hcx⟩ := hC.1.1 x hxC
      have hcT : c ∉ T := fun h => hxW (hclosed c (hTW h) x hcx)
      exact ⟨c,mem_union_left _ (mem_sdiff.mpr ⟨hc,hcT⟩),hcx⟩
  have hsplit := card_sdiff_add_card_eq_card hTC
  have hbound := card_union_le A L
  have hLcard : L.card = D.card := card_image_of_injective _ Subtype.val_injective
  have hmin := hC.1.2 N hdom
  have hcN : N.card = C.card := by
    change A.card + T.card = C.card at hsplit
    change C.card ≤ (A ∪ L).card at hmin
    change (A ∪ L).card = C.card
    omega
  have he : edgePairs G N = edgePairs G A := by
    apply Subset.antisymm
    · intro e he
      obtain ⟨hm,hadj⟩ := mem_filter.mp he
      obtain ⟨hp,hq⟩ := mem_product.mp hm
      have hpA : e.1 ∈ A := by
        rcases mem_union.mp hp with hpA | hpL
        · exact hpA
        · rcases mem_union.mp hq with hqA | hqL
          · exact (hLA _ hpL _ hqA hadj).elim
          · exact (hLL _ hpL _ hqL hadj).elim
      have hqA : e.2 ∈ A := by
        rcases mem_union.mp hq with hqA | hqL
        · exact hqA
        · exact (hLA _ hqL _ hpA hadj.symm).elim
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hpA,hqA⟩,hadj⟩
    · exact edgePairs_mono G subset_union_left
  have hAu : A ⊆ C.erase u := by
    intro x hx
    exact mem_erase.mpr ⟨fun he => (mem_sdiff.mp hx).2 (he.symm ▸ hu),(mem_sdiff.mp hx).1⟩
  have hle := card_le_card (edgePairs_mono G hAu)
  have hlt := card_lt_card (edgePairs_erase_strict G (hTC hu) (hTC hv) huv)
  have hh := hC.2 N hdom hcN
  rw [he] at hh
  omega

theorem critical_six_independent_lower {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G 3)
    (heq : (gammaK G 0 : ℝ) = (Fintype.card V : ℝ)/2) {u : V}
    (hu : u ∈ criticalPositiveCore K)
    (D : Finset {x // x ∈ (fullBlock K u : Set V)})
    (hD : Dominates (G.induce (fullBlock K u : Set V)) D)
    (hind : ∀ x ∈ D, ∀ y ∈ D, ¬ G.Adj x.val y.val) : 3 ≤ D.card := by
  have hdu : 0 < degreeIn G K.C u := by rw [critical_positive_type K hK 0 hMax heq hu]; omega
  obtain ⟨v,hv⟩ := card_pos.mp hdu
  obtain ⟨hvC,huv⟩ := mem_filter.mp hv
  have hb := critical_positive_block K hK 0 hMax heq hu
  have hl := least_core_closed_block_independent_lower G K.C (closedWithin G K.C u) (fullBlock K u) hK
    (closedWithin_subset (mem_filter.mp hu).1) subset_union_left
    (by
      intro x hxC hxW
      rcases mem_union.mp hxW with hxB | hxP
      · exact hxB
      · obtain ⟨c,hc,hxc⟩ := mem_biUnion.mp hxP
        exact (disjoint_left.mp K.disjoint hxC
          (K.part_subset c (closedWithin_subset (mem_filter.mp hu).1 hc) hxc)).elim)
    (critical_fullBlock_no_escape K hK 0 hMax heq hu)
    (mem_insert_self _ _) (mem_insert_of_mem (mem_filter.mpr ⟨hvC,huv⟩)) huv D hD hind
  have hc : (closedWithin G K.C u).card = 2 := by simpa using hb.1
  omega

end DirectionA
