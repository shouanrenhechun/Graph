import DirectionA.CriticalZeroCrossExclusion
import DirectionA.SixExceptionClassification

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Replacing an owned block containing a core edge by an independent
dominating set costs more vertices whenever the other cores see no vertex
of the replacement. Edges between external vertices of different blocks
are allowed. -/
theorem least_edge_owned_replacement_lower {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (T : Finset V) (hTC : T ⊆ K.C)
    {u v : V} (hu : u ∈ T) (hv : v ∈ T) (huv : G.Adj u v)
    (D : Finset {z // z ∈ (allocationBlocks K T : Set V)})
    (hD : Dominates (G.induce (allocationBlocks K T : Set V)) D)
    (hind : ∀ x ∈ D, ∀ y ∈ D, ¬ G.Adj x.val y.val)
    (hsep : ∀ x ∈ D, ∀ y ∈ K.C \ T, ¬ G.Adj x.val y) : T.card < D.card := by
  let W := allocationBlocks K T
  let S := K.C \ T
  let L := D.image Subtype.val
  let N := L ∪ S
  have hdom : Dominates G N := by
    intro w hw
    by_cases hwW : w ∈ W
    · obtain ⟨z,hz,hzw⟩ := hD ⟨w,hwW⟩
        (fun h => hw (mem_union_left _ (mem_image.mpr ⟨⟨w,hwW⟩,h,rfl⟩)))
      exact ⟨z.val,mem_union_left _ (mem_image.mpr ⟨z,hz,rfl⟩),hzw⟩
    · have hCQ : w ∈ K.C ∪ K.Q := by rw [K.union_eq]; exact mem_univ _
      rcases mem_union.mp hCQ with hwC | hwQ
      · exact (hw (mem_union_right _ (mem_sdiff.mpr ⟨hwC,fun h => hwW (mem_union_left _ h)⟩))).elim
      · obtain ⟨c,hc,hwc⟩ := exists_part_owner K hwQ
        have hct : c ∉ T := fun h => hwW (mem_union_right _ (mem_biUnion.mpr ⟨c,h,hwc⟩))
        exact ⟨c,mem_union_right _ (mem_sdiff.mpr ⟨hc,hct⟩),K.part_adj c hc w hwc⟩
  by_contra hn
  have hsplit : S.card + T.card = K.C.card := card_sdiff_add_card_eq_card hTC
  have hcard : N.card = K.C.card := by
    have hlo := hK.1.2 N hdom
    have hhi : N.card ≤ L.card + S.card := card_union_le _ _
    have hL : L.card = D.card := card_image_of_injective _ Subtype.val_injective
    omega
  have hEnds {a b : V} (ha : a ∈ N) (hb : b ∈ N) (hab : G.Adj a b) : a ∈ K.C.erase u := by
    rcases mem_union.mp ha with haL | haS
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp haL
      rcases mem_union.mp hb with hbL | hbS
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp hbL
        exact (hind p hp q hq hab).elim
      · exact (hsep p hp _ hbS hab).elim
    · exact mem_erase.mpr ⟨fun he => (mem_sdiff.mp haS).2 (he.symm ▸ hu),(mem_sdiff.mp haS).1⟩
  have hsub : edgePairs G N ⊆ edgePairs G (K.C.erase u) := by
    intro e he
    obtain ⟨hab,hadj⟩ := mem_filter.mp he
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hEnds ha hb hadj,hEnds hb ha hadj.symm⟩,hadj⟩
  have hh := hK.2 N hdom hcard
  have hle := card_le_card hsub
  have hlt := card_lt_card (edgePairs_erase_strict G (hTC hu) (hTC hv) huv)
  omega

/-- In an original clean block even a replacement using some old cores
cannot create edges to the retained core. Assigned external points are
private, and the two old cores form a component of the core graph. -/
theorem cubic_clean_independent_lower {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (c : K.C)
    (hc : CleanCoreAt G K.C (criticalGoodCores K 0) c)
    (D : Finset {v // v ∈ (fullBlock K c.val : Set V)})
    (hd : Dominates (G.induce (fullBlock K c.val : Set V)) D)
    (hi : ∀ x ∈ D, ∀ y ∈ D, ¬ G.Adj x.val y.val) : 3 ≤ D.card := by
  let B := closedWithin G K.C c.val
  have hg := hc.1 c (SimpleGraph.Reachable.refl c)
  have hpos : 0 < degreeIn G K.C c.val := by rw [(mem_filter.mp hg).2.2]; decide
  obtain ⟨w,hw⟩ := card_pos.mp hpos
  obtain ⟨hwC,hcw⟩ := mem_filter.mp hw
  have hwB : w ∈ B := mem_insert_of_mem (mem_filter.mpr ⟨hwC,hcw⟩)
  have hsep (x : {v // v ∈ (fullBlock K c.val : Set V)}) (a : V)
      (ha : a ∈ K.C \ B) : ¬ G.Adj x.val a := by
    intro hxa
    rcases mem_union.mp x.property with hxB | hxP
    · have hh : a ∈ closedWithin G K.C x.val :=
        mem_insert_of_mem (mem_filter.mpr ⟨(mem_sdiff.mp ha).1,hxa⟩)
      rw [clean_closed_member_same G K.C _ hc hxB] at hh
      exact (mem_sdiff.mp ha).2 hh
    · obtain ⟨d,hdB,hxd⟩ := mem_biUnion.mp hxP
      have hpriv : x.val ∈ externalPrivateNeighbors G K.C d :=
        (critical_good_private K 0 hK (clean_closed_good G K.C _ hc hdB)).symm ▸ hxd
      have he := ((mem_externalPrivateNeighbors G K.C d x.val).mp hpriv).2.2 a (mem_sdiff.mp ha).1 hxa.symm
      exact (mem_sdiff.mp ha).2 (he.symm ▸ hdB)
  have h := least_edge_owned_replacement_lower K hK B (closedWithin_subset c.property)
    (mem_insert_self _ _) hwB hcw D hd hi (fun x _ a ha => hsep x a ha)
  have hB : B.card = 2 := (critical_clean_core_component_iso K 0 c hc).1
  change B.card < D.card at h
  exact Nat.succ_le_of_lt (show 2 < D.card from hB ▸ h)

/-- Every original clean six-point block is one of the four canonical
models, including before any deletion of edges to other blocks. -/
theorem cubic_clean_six_exception_iso {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (c : K.C)
    (hc : CleanCoreAt G K.C (criticalGoodCores K 0) c) :
    ∃ t : Fin 4, Nonempty (sixException t ≃g G.induce (fullBlock K c.val : Set V)) := by
  let B := closedWithin G K.C c.val
  have hBC : B ⊆ K.C := closedWithin_subset c.property
  have hgood : B ⊆ criticalGoodCores K 0 := clean_closed_good G K.C _ hc
  obtain ⟨r,⟨e⟩⟩ := private_two_core_cross_iso K B
    (critical_clean_core_component_iso K 0 c hc).1 hBC
    (fun d hd => (mem_filter.mp (hgood hd)).2.1) (critical_sample_block_clique K 0 hc)
    (by
      intro d hd x hxd a ha hax
      have hp : x ∈ externalPrivateNeighbors G K.C d :=
        (critical_good_private K 0 hK (hgood hd)).symm ▸ hxd
      exact ((mem_externalPrivateNeighbors G K.C d x).mp hp).2.2 a (hBC ha) hax)
    (by
      intro d hd
      obtain ⟨hdC,ha,hdeg⟩ := mem_filter.mp (hgood hd)
      exact least_edge_two_part_independent K hK hdC (by rw [hdeg]; decide) ha)
  rcases six_dichotomy_iso r with hsmall | ⟨t,⟨f⟩⟩
  · obtain ⟨D,_,hcard,hd,hind⟩ := hsmall
    have hi : ∀ x ∈ D.image e, ∀ y ∈ D.image e, ¬ G.Adj x.val y.val := by
      intro x hx y hy hxy
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
      exact hind p hp q hq (e.map_rel_iff.mp hxy)
    have h := cubic_clean_independent_lower K hK c hc (D.image e) (dominates_iso_image e hd) hi
    have hD : 3 ≤ D.card := calc
      3 ≤ (D.image e).card := h
      _ = D.card := card_image_of_injective _ e.injective
    omega
  · exact ⟨t,⟨f.trans e⟩⟩

end DirectionA
