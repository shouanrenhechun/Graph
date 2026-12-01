import DirectionA.PropertyModelLower
import DirectionA.PropertyDeficitTransfer

namespace DirectionA
open Finset ForestBipartite DominationTransfer
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem property_half_upper (G : SimpleGraph V) (Δ k : ℕ)
    (hhalf : Δ ≤ 2*k+3) (hno : NoIsolates G) (hMax : MaxDegreeLE G Δ)
    (P : Finset V → Prop) (hL : ∀ D, DegenerateOn G k D → P D)
    (hf : ∃ D, Dominates G D ∧ P D) :
    (gamma G P hf:ℝ) ≤ (Fintype.card V:ℝ)/2 := by
  have hp : (gamma G P hf:ℝ) ≤ gammaK G k := by
    exact_mod_cast property_gamma_le_gammaK G k P hL hf
  have hu := deficit_nonneg Δ k hno hMax
  rw [deficit_eq_half Δ k hhalf] at hu
  unfold halfDeficit at hu
  linarith

/-- Half equality for a sandwich property is equivalent to half equality
for k-degenerate domination. No property restriction to components is used. -/
theorem sandwich_half_equality_iff_gammaK (G : SimpleGraph V) (Δ k : ℕ)
    (hΔ : 1 ≤ Δ) (hhalf : Δ ≤ 2*k+3) (hno : NoIsolates G) (hMax : MaxDegreeLE G Δ)
    (P : Finset V → Prop) (hL : ∀ D, DegenerateOn G k D → P D)
    (hU : ∀ D, P D → CliqueBound G k D)
    (hf : ∃ D, Dominates G D ∧ P D) :
    (gamma G P hf:ℝ) = (Fintype.card V:ℝ)/2 ↔
      (gammaK G k:ℝ) = (Fintype.card V:ℝ)/2 := by
  have hu := property_half_upper G Δ k hhalf hno hMax P hL hf
  constructor
  · intro he
    have hp : (gamma G P hf:ℝ) ≤ gammaK G k := by
      exact_mod_cast property_gamma_le_gammaK G k P hL hf
    have hb := deficit_nonneg Δ k hno hMax
    rw [deficit_eq_half Δ k hhalf] at hb
    unfold halfDeficit at hb
    linarith
  · intro he
    have hm := (half_range_equality_iff_connectedComponents G Δ k hΔ hhalf hno hMax).mp he
    obtain ⟨D,hD,hP,hcard⟩ := gamma_spec G P hf
    have hl := halfRange_models_global_clique_lower G Δ k hm hD (hU D hP)
    rw [hcard] at hl
    have hlR : (Fintype.card V:ℝ) ≤ 2*(gamma G P hf:ℝ) := by exact_mod_cast hl
    linarith

/-- Complete half-range classification for arbitrary sandwich properties.
The right side contains only actual component models and graph isomorphisms. -/
theorem sandwich_half_equality_iff_connectedComponents (G : SimpleGraph V) (Δ k : ℕ)
    (hΔ : 1 ≤ Δ) (hhalf : Δ ≤ 2*k+3) (hno : NoIsolates G) (hMax : MaxDegreeLE G Δ)
    (P : Finset V → Prop) (hL : ∀ D, DegenerateOn G k D → P D)
    (hU : ∀ D, P D → CliqueBound G k D)
    (hf : ∃ D, Dominates G D ∧ P D) :
    (gamma G P hf:ℝ) = (Fintype.card V:ℝ)/2 ↔
      ∀ c : G.ConnectedComponent, HalfRangeComponentModel c.toSimpleGraph Δ k := by
  exact (sandwich_half_equality_iff_gammaK G Δ k hΔ hhalf hno hMax P hL hU hf).trans
    (half_range_equality_iff_connectedComponents G Δ k hΔ hhalf hno hMax)

theorem sandwich_half_zero_deficit_iff_connectedComponents (G : SimpleGraph V) (Δ k : ℕ)
    (hΔ : 1 ≤ Δ) (hhalf : Δ ≤ 2*k+3) (hno : NoIsolates G) (hMax : MaxDegreeLE G Δ)
    (P : Finset V → Prop) (hL : ∀ D, DegenerateOn G k D → P D)
    (hU : ∀ D, P D → CliqueBound G k D)
    (hf : ∃ D, Dominates G D ∧ P D) :
    propertyDeficit G (1/2) P hf = 0 ↔
      ∀ c : G.ConnectedComponent, HalfRangeComponentModel c.toSimpleGraph Δ k := by
  have he : propertyDeficit G (1/2) P hf = 0 ↔
      (gamma G P hf:ℝ) = (Fintype.card V:ℝ)/2 := by
    unfold propertyDeficit
    constructor <;> intro h <;> linarith
  exact he.trans (sandwich_half_equality_iff_connectedComponents G Δ k hΔ hhalf hno hMax P hL hU hf)

/-- Direct interface to the property-family API of DominationTransfer;
feasibility is derived from the lower sandwich inclusion. -/
theorem propertyFamily_half_equality_iff_connectedComponents (K : FiniteGraph) (Δ k : ℕ)
    (hΔ : 1 ≤ Δ) (hhalf : Δ ≤ 2*k+3)
    (hno : NoIsolates K.graph) (hMax : MaxDegreeLE K.graph Δ)
    (P : PropertyFamily) (hL : ContainsDegenerate k P) (hU : ForbidsClique k P) :
    (gammaP k P hL K:ℝ) = (Fintype.card K.Vertex:ℝ)/2 ↔
      ∀ c : K.graph.ConnectedComponent, HalfRangeComponentModel c.toSimpleGraph Δ k := by
  exact sandwich_half_equality_iff_connectedComponents K.graph Δ k hΔ hhalf hno hMax
    (P K) (hL K) (hU K) (property_feasible k P hL K)

end DirectionA
