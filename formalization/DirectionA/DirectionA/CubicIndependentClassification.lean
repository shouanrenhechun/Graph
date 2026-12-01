import DirectionA.SixExceptionClassification

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

def CubicIndependentModel (F : SimpleGraph V) : Prop :=
  HalfComponentModel F 3 ∨ ∃ t : Fin 4, Nonempty (sixException t ≃g F)

theorem cubicIndependentModel_iso {F : SimpleGraph V} {J : SimpleGraph W}
    (e : F ≃g J) (h : CubicIndependentModel F) : CubicIndependentModel J := by
  rcases h with hh | he
  · exact Or.inl (halfComponentModel_iso e 3 hh)
  · obtain ⟨t,⟨f⟩⟩ := he
    exact Or.inr ⟨t,⟨f.trans e⟩⟩

theorem cubicIndependentModel_card {F : SimpleGraph V} (h : CubicIndependentModel F) :
    Fintype.card V = 2*gammaK F 0 := by
  rcases h with hh | he
  · exact halfComponentModel_card 3 0 hh
  · obtain ⟨t,⟨e⟩⟩ := he
    have hg := gammaK_iso e 0
    rw [six_exception_gamma] at hg
    have hc : Fintype.card V = 6 := by
      simpa [SixVertex] using (Fintype.card_congr e.toEquiv).symm
    omega

theorem cubicIndependentModel_global_lower (G : SimpleGraph V)
    (h : ∀ x, CubicIndependentModel (G.induce {z | G.Reachable x z})) :
    Fintype.card V ≤ 2*gammaK G 0 := by
  apply componentwise_half_lower G 0
  intro c
  letI : Fintype c := Fintype.ofFinite _
  obtain ⟨u,hu⟩ := c.nonempty_supp
  exact (cubicIndependentModel_card (cubicIndependentModel_iso (component_root_iso c u hu) (h u))).le

theorem cubic_independent_model_necessity (G : SimpleGraph V) (hno : NoIsolates G)
    (hMax : MaxDegreeLE G 3) (heq : (gammaK G 0 : ℝ) = (Fintype.card V : ℝ)/2) :
    ∀ x, CubicIndependentModel (G.induce {z | G.Reachable x z}) := by
  obtain ⟨K,hK⟩ := exists_least_edge_allocation G hno
  intro x
  by_cases hxW : x ∈ criticalZeroVertices K
  · exact Or.inl (critical_zero_original_component_models K hK 0 hMax heq ⟨x,hxW⟩)
  · right
    have hxCQ : x ∈ K.C ∪ K.Q := by rw [K.union_eq]; exact mem_univ _
    rcases mem_union.mp hxCQ with hxC | hxQ
    · have hp : x ∈ criticalZeroCore K ∪ criticalPositiveCore K := by
        rw [(critical_core_partition K hK 0 hMax heq).1]; exact hxC
      rcases mem_union.mp hp with hxZ | hxS
      · exact (hxW (mem_union_left _ hxZ)).elim
      · exact critical_six_exception_reachable K hK hMax heq hxS
    · obtain ⟨u,hu,hxu⟩ := exists_part_owner K hxQ
      have hp : u ∈ criticalZeroCore K ∪ criticalPositiveCore K := by
        rw [(critical_core_partition K hK 0 hMax heq).1]; exact hu
      rcases mem_union.mp hp with huZ | huS
      · exact (hxW (mem_union_right _ (mem_biUnion.mpr ⟨u,huZ,hxu⟩))).elim
      · obtain ⟨t,⟨e⟩⟩ := critical_six_exception_reachable K hK hMax heq huS
        exact ⟨t,⟨e.trans (reachable_component_iso (K.part_adj u hu x hxu).reachable.symm)⟩⟩

theorem cubic_independent_equality_iff_components (G : SimpleGraph V) (hno : NoIsolates G)
    (hMax : MaxDegreeLE G 3) : (gammaK G 0 : ℝ) = (Fintype.card V : ℝ)/2 ↔
      ∀ x, CubicIndependentModel (G.induce {z | G.Reachable x z}) := by
  constructor
  · exact cubic_independent_model_necessity G hno hMax
  · intro h
    have hl := cubicIndependentModel_global_lower G h
    have hlR : (Fintype.card V : ℝ) ≤ 2*gammaK G 0 := by exact_mod_cast hl
    have hu := deficit_nonneg 3 0 hno hMax
    rw [deficit_eq_half 3 0 (by omega)] at hu
    unfold halfDeficit at hu
    linarith

theorem cubic_independent_equality_iff_connectedComponents (G : SimpleGraph V) (hno : NoIsolates G)
    (hMax : MaxDegreeLE G 3) : (gammaK G 0 : ℝ) = (Fintype.card V : ℝ)/2 ↔
      ∀ c : G.ConnectedComponent, CubicIndependentModel c.toSimpleGraph := by
  rw [cubic_independent_equality_iff_components G hno hMax]
  constructor
  · intro h c
    obtain ⟨u,hu⟩ := c.nonempty_supp
    exact cubicIndependentModel_iso (component_root_iso c u hu) (h u)
  · intro h u
    exact cubicIndependentModel_iso
      (component_root_iso (G.connectedComponentMk u) u (SimpleGraph.ConnectedComponent.connectedComponentMk_mem)).symm
      (h (G.connectedComponentMk u))

end DirectionA
