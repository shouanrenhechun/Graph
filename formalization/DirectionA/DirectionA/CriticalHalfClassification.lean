import DirectionA.CriticalCoronaComponents

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Structural models for the critical range k>=1. The double-leaf branch
contains only an actual graph isomorphism, not a domination-number assumption. -/
def CriticalComponentModel (F : SimpleGraph V) (k : ℕ) : Prop :=
  HalfComponentModel F (2*k+3) ∨ Nonempty (corona (2*k+2) 2 ≃g F)

theorem criticalComponentModel_iso {F : SimpleGraph V} {J : SimpleGraph W}
    (e : F ≃g J) (k : ℕ) (h : CriticalComponentModel F k) : CriticalComponentModel J k := by
  rcases h with hh | hd
  · exact Or.inl (halfComponentModel_iso e (2*k+3) hh)
  · obtain ⟨f⟩ := hd
    exact Or.inr ⟨f.trans e⟩

theorem criticalComponentModel_card {F : SimpleGraph V} (k : ℕ)
    (h : CriticalComponentModel F k) : Fintype.card V = 2*gammaK F k := by
  rcases h with hh | hd
  · exact halfComponentModel_card (2*k+3) k hh
  · obtain ⟨e⟩ := hd
    have hg0 : gammaK (corona (2*k+2) 2) k = k+1+2*((2*k+2)-k-1) :=
      DominationTransfer.corona_gamma (2*k+2) 2 k (by omega) (by omega)
        (DegenerateOn (corona (2*k+2) 2) k) (fun _ h => h)
        (fun _ h => degenerate_cliqueBound h) (exists_degenerate_dominating _ k)
    have hg := gammaK_iso e k
    rw [hg0] at hg
    have hc : Fintype.card V = (2*k+2)*3 := by
      simpa [CoronaVertex] using (Fintype.card_congr e.toEquiv).symm
    omega

theorem criticalComponentModel_global_lower (G : SimpleGraph V) (k : ℕ)
    (h : ∀ u, CriticalComponentModel (G.induce {z | G.Reachable u z}) k) :
    Fintype.card V ≤ 2*gammaK G k := by
  apply componentwise_half_lower G k
  intro c
  letI : Fintype c := Fintype.ofFinite _
  obtain ⟨u,hu⟩ := c.nonempty_supp
  have hh := criticalComponentModel_iso (component_root_iso c u hu) k (h u)
  exact (criticalComponentModel_card k hh).le

theorem critical_equality_model_necessity (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) :
    ∀ x, CriticalComponentModel (G.induce {z | G.Reachable x z}) k := by
  obtain ⟨K,hK⟩ := exists_least_edge_allocation G hno
  intro x
  by_cases hxW : x ∈ criticalZeroVertices K
  · exact Or.inl (critical_zero_original_component_models K hK k hMax heq ⟨x,hxW⟩)
  · right
    have hxCQ : x ∈ K.C ∪ K.Q := by rw [K.union_eq]; exact mem_univ _
    rcases mem_union.mp hxCQ with hxC | hxQ
    · have hp : x ∈ criticalZeroCore K ∪ criticalPositiveCore K := by
        rw [(critical_core_partition K hK k hMax heq).1]; exact hxC
      rcases mem_union.mp hp with hxZ | hxS
      · exact (hxW (mem_union_left _ hxZ)).elim
      · exact critical_positive_corona_reachable K hK k hk hMax heq hxS
    · obtain ⟨u,hu,hxu⟩ := exists_part_owner K hxQ
      have hp : u ∈ criticalZeroCore K ∪ criticalPositiveCore K := by
        rw [(critical_core_partition K hK k hMax heq).1]; exact hu
      rcases mem_union.mp hp with huZ | huS
      · exact (hxW (mem_union_right _ (mem_biUnion.mpr ⟨u,huZ,hxu⟩))).elim
      · obtain ⟨e⟩ := critical_positive_corona_reachable K hK k hk hMax heq huS
        exact ⟨e.trans (reachable_component_iso (K.part_adj u hu x hxu).reachable.symm)⟩

theorem critical_equality_iff_components (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G (2*k+3)) :
    (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2 ↔
      ∀ x, CriticalComponentModel (G.induce {z | G.Reachable x z}) k := by
  constructor
  · exact critical_equality_model_necessity G k hk hno hMax
  · intro h
    have hl := criticalComponentModel_global_lower G k h
    have hlR : (Fintype.card V : ℝ) ≤ 2*gammaK G k := by exact_mod_cast hl
    have hu := deficit_nonneg (2*k+3) k hno hMax
    rw [deficit_eq_half (2*k+3) k (by omega)] at hu
    unfold halfDeficit at hu
    linarith

theorem critical_equality_iff_connectedComponents (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G (2*k+3)) :
    (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2 ↔
      ∀ c : G.ConnectedComponent, CriticalComponentModel c.toSimpleGraph k := by
  rw [critical_equality_iff_components G k hk hno hMax]
  constructor
  · intro h c
    obtain ⟨u,hu⟩ := c.nonempty_supp
    exact criticalComponentModel_iso (component_root_iso c u hu) k (h u)
  · intro h u
    exact criticalComponentModel_iso
      (component_root_iso (G.connectedComponentMk u) u (SimpleGraph.ConnectedComponent.connectedComponentMk_mem)).symm
      k (h (G.connectedComponentMk u))

theorem forest_five_equality_iff_components (G : SimpleGraph V) (hno : NoIsolates G)
    (hMax : MaxDegreeLE G 5) :
    (gammaK G 1 : ℝ) = (Fintype.card V : ℝ)/2 ↔
      ∀ c : G.ConnectedComponent, CriticalComponentModel c.toSimpleGraph 1 :=
  critical_equality_iff_connectedComponents G 1 (by omega) hno hMax

end DirectionA
