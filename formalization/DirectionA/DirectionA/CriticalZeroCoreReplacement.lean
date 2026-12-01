import DirectionA.CriticalZeroClassification
import DominationTransfer.Consistency

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem critical_zero_disjoint_positive {G : SimpleGraph V} (K : Allocation G) :
    Disjoint (criticalZeroVertices K) (criticalPositiveCore K) := by
  apply disjoint_left.mpr
  intro x hx hs
  rcases mem_union.mp hx with hz | hp
  · have h1 := (mem_filter.mp hz).2
    have h2 := (mem_filter.mp hs).2
    omega
  · obtain ⟨z,hz,hxz⟩ := mem_biUnion.mp hp
    exact disjoint_left.mp K.disjoint (mem_filter.mp hs).1
      (K.part_subset z (mem_filter.mp hz).1 hxz)

theorem critical_zero_forced_independent {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2)
    (y : {x // x ∈ (criticalZeroVertices K : Set V)}) :
    ∃ D : Finset {x // x ∈ (criticalZeroVertices K : Set V)}, y ∈ D ∧
      Dominates (G.induce (criticalZeroVertices K : Set V)) D ∧
      (∀ a ∈ D, ∀ b ∈ D, ¬ G.Adj a.val b.val) ∧ D.card = (criticalZeroCore K).card := by
  obtain ⟨M⟩ := critical_zero_perfect_pairing K hK k hMax heq
  obtain ⟨D,hy,hd,hdeg,hcard⟩ := pairing_forced_vertex M 0 y
  have hind := (degenerate_zero_iff_independent _ D).mp hdeg
  have hl := critical_zero_replacement K hK k hMax heq D hd
  have hn : Fintype.card {x // x ∈ (criticalZeroVertices K : Set V)} =
      2*(criticalZeroCore K).card := by simpa using critical_zero_card K
  rw [hn] at hcard
  have huR : (D.card : ℝ) ≤ (criticalZeroCore K).card := by
    push_cast at hcard
    linarith
  have hu : D.card ≤ (criticalZeroCore K).card := by exact_mod_cast huR
  exact ⟨D,hy,hd,hind,by omega⟩

theorem critical_zero_lift_dominates {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2)
    (D : Finset {x // x ∈ (criticalZeroVertices K : Set V)})
    (hD : Dominates (G.induce (criticalZeroVertices K : Set V)) D) :
    Dominates G (D.image Subtype.val ∪ criticalPositiveCore K) := by
  intro v hvB
  by_cases hvW : v ∈ criticalZeroVertices K
  · have hn : (⟨v,hvW⟩ : {x // x ∈ (criticalZeroVertices K : Set V)}) ∉ D := by
      intro h
      exact hvB (mem_union_left _ (mem_image.mpr ⟨⟨v,hvW⟩,h,rfl⟩))
    obtain ⟨w,hw,hwv⟩ := hD ⟨v,hvW⟩ hn
    exact ⟨w.val,mem_union_left _ (mem_image.mpr ⟨w,hw,rfl⟩),hwv⟩
  · have hvCQ : v ∈ K.C ∪ K.Q := by rw [K.union_eq]; exact mem_univ _
    rcases mem_union.mp hvCQ with hvC | hvQ
    · have hp : v ∈ criticalZeroCore K ∪ criticalPositiveCore K := by
        rw [(critical_core_partition K hK k hMax heq).1]; exact hvC
      rcases mem_union.mp hp with hz | hs
      · exact (hvW (mem_union_left _ hz)).elim
      · exact (hvB (mem_union_right _ hs)).elim
    · obtain ⟨c,hc,hvc⟩ := exists_part_owner K hvQ
      have hp : c ∈ criticalZeroCore K ∪ criticalPositiveCore K := by
        rw [(critical_core_partition K hK k hMax heq).1]; exact hc
      rcases mem_union.mp hp with hz | hs
      · exact (hvW (mem_union_right _ (mem_biUnion.mpr ⟨c,hz,hvc⟩))).elim
      · exact ⟨c,mem_union_right _ hs,K.part_adj c hc v hvc⟩

/-- An independent optimum of the zero part may replace the original zero
core while preserving both ordinary minimum order and minimum internal edges. -/
theorem critical_zero_replace_least_core {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2)
    (D : Finset {x // x ∈ (criticalZeroVertices K : Set V)})
    (hD : Dominates (G.induce (criticalZeroVertices K : Set V)) D)
    (hind : ∀ a ∈ D, ∀ b ∈ D, ¬ G.Adj a.val b.val)
    (hc : D.card = (criticalZeroCore K).card) :
    IsLeastEdgeMinimumCore G (D.image Subtype.val ∪ criticalPositiveCore K) := by
  let L := D.image Subtype.val
  let S := criticalPositiveCore K
  let B := L ∪ S
  have hLW : L ⊆ criticalZeroVertices K := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := mem_image.mp hx
    exact z.property
  have hd : Disjoint L S := (critical_zero_disjoint_positive K).mono_left hLW
  have hcard : B.card = K.C.card := by
    rw [card_union_of_disjoint hd,card_image_of_injective _ Subtype.val_injective,hc,
      ← (critical_core_partition K hK k hMax heq).1,
      card_union_of_disjoint (critical_core_partition K hK k hMax heq).2]
  have hLS : ∀ a ∈ L, ∀ b ∈ S, ¬ G.Adj a b := by
    intro a ha b hb hab
    exact critical_positive_avoids_zero_vertices K hK k hMax heq b hb a (hLW ha) hab.symm
  have hLL : ∀ a ∈ L, ∀ b ∈ L, ¬ G.Adj a b := by
    intro a ha b hb hab
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
    exact hind x hx y hy hab
  have hBS : edgePairs G B = edgePairs G S := by
    apply Subset.antisymm
    · intro e he
      obtain ⟨hm,hab⟩ := mem_filter.mp he
      obtain ⟨ha,hb⟩ := mem_product.mp hm
      have haS : e.1 ∈ S := by
        rcases mem_union.mp ha with haL | haS
        · rcases mem_union.mp hb with hbL | hbS
          · exact (hLL _ haL _ hbL hab).elim
          · exact (hLS _ haL _ hbS hab).elim
        · exact haS
      have hbS : e.2 ∈ S := by
        rcases mem_union.mp hb with hbL | hbS
        · exact (hLS _ hbL _ haS hab.symm).elim
        · exact hbS
      exact mem_filter.mpr ⟨mem_product.mpr ⟨haS,hbS⟩,hab⟩
    · exact edgePairs_mono G subset_union_right
  have hCS : edgePairs G K.C = edgePairs G S := by
    apply Subset.antisymm
    · intro e he
      obtain ⟨hm,hab⟩ := mem_filter.mp he
      obtain ⟨ha,hb⟩ := mem_product.mp hm
      have hh := critical_core_edge_types K hK k hMax heq ha hb hab
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨ha,hh.1.1⟩,
        mem_filter.mpr ⟨hb,hh.2.1⟩⟩,hab⟩
    · exact edgePairs_mono G (filter_subset _ _)
  refine ⟨⟨critical_zero_lift_dominates K hK k hMax heq D hD,?_⟩,?_⟩
  · intro E hE
    rw [hcard]
    exact hK.1.2 E hE
  · intro E hE hcE
    rw [hBS,← hCS]
    exact hK.2 E hE (hcE.trans hcard)

end DirectionA
