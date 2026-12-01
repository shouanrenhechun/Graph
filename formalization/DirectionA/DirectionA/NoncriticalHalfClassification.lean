import DirectionA.HalfComponentFamily

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem half_noncritical_model_necessity (G : SimpleGraph V) (Δ k : ℕ)
    (hΔ : 1 ≤ Δ) (hno : NoIsolates G) (hMax : MaxDegreeLE G Δ)
    (hhalf : Δ ≤ 2 * k + 2) (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ) / 2) :
    ∀ u, HalfComponentModel (G.induce {z | G.Reachable u z}) Δ := by
  intro u
  letI : Fintype {z // G.Reachable u z} := Fintype.ofFinite _
  have hF := maxDegree_induce {z | G.Reachable u z} Δ hMax
  rcases half_noncritical_component_classification G Δ k hno hMax hhalf heq u with hs | hl
  · obtain ⟨e⟩ := hs
    exact Or.inl ⟨square_iso_degree_bound e Δ hF,⟨e⟩⟩
  · obtain ⟨C,⟨e⟩⟩ := hl
    exact halfComponentModel_of_leaf_iso e Δ hΔ hF

/-- A4.1.1, noncritical range: an actual equality iff an actual component
isomorphism family. The converse accepts external finite base-graph witnesses. -/
theorem half_noncritical_equality_iff_components (G : SimpleGraph V) (Δ k : ℕ)
    (hΔ : 1 ≤ Δ) (hno : NoIsolates G) (hMax : MaxDegreeLE G Δ) (hhalf : Δ ≤ 2 * k + 2) :
    (gammaK G k : ℝ) = (Fintype.card V : ℝ) / 2 ↔
      ∀ u, HalfComponentModel (G.induce {z | G.Reachable u z}) Δ := by
  constructor
  · exact half_noncritical_model_necessity G Δ k hΔ hno hMax hhalf
  · intro h
    have hl := halfComponentModel_global_lower G Δ k h
    have hlR : (Fintype.card V : ℝ) ≤ 2 * gammaK G k := by exact_mod_cast hl
    have hu := deficit_nonneg Δ k hno hMax
    rw [deficit_eq_half Δ k (by omega)] at hu
    unfold halfDeficit at hu
    linarith

theorem half_noncritical_equality_iff_connectedComponents (G : SimpleGraph V) (Δ k : ℕ)
    (hΔ : 1 ≤ Δ) (hno : NoIsolates G) (hMax : MaxDegreeLE G Δ) (hhalf : Δ ≤ 2 * k + 2) :
    (gammaK G k : ℝ) = (Fintype.card V : ℝ) / 2 ↔
      ∀ c : G.ConnectedComponent, HalfComponentModel c.toSimpleGraph Δ := by
  rw [half_noncritical_equality_iff_components G Δ k hΔ hno hMax hhalf]
  constructor
  · intro h c
    obtain ⟨u,hu⟩ := c.nonempty_supp
    exact halfComponentModel_iso (component_root_iso c u hu) Δ (h u)
  · intro h u
    exact halfComponentModel_iso
      (component_root_iso (G.connectedComponentMk u) u (SimpleGraph.ConnectedComponent.connectedComponentMk_mem)).symm
      Δ (h (G.connectedComponentMk u))

end DirectionA
