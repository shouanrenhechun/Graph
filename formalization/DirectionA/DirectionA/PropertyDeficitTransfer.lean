import DirectionA.Budget
import DirectionA.HalfCoreBudget

namespace DirectionA
open Finset ForestBipartite DominationTransfer
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Feasibility follows from inclusion of the degenerate sets, without
heredity or any closure assumption on the property. -/
theorem property_dominating_feasible (G : SimpleGraph V) (k : ℕ)
    (P : Finset V → Prop) (hL : ∀ D, DegenerateOn G k D → P D) :
    ∃ D, Dominates G D ∧ P D := by
  obtain ⟨D,hD,hdeg⟩ := exists_degenerate_dominating G k
  exact ⟨D,hD,hL D hdeg⟩

theorem property_gamma_le_gammaK (G : SimpleGraph V) (k : ℕ)
    (P : Finset V → Prop) (hL : ∀ D, DegenerateOn G k D → P D)
    (hf : ∃ D, Dominates G D ∧ P D) : gamma G P hf ≤ gammaK G k := by
  obtain ⟨D,hD,hdeg,hcard⟩ :=
    gamma_spec G (DegenerateOn G k) (exists_degenerate_dominating G k)
  have h := gamma_le G P hf hD (hL D hdeg)
  change D.card = gammaK G k at hcard
  simpa only [hcard] using h

/-- The deficit uses the actual minimum cardinality for P. The real
coefficient c can be the exact extremal constant or one half. -/
noncomputable def propertyDeficit (G : SimpleGraph V) (c : ℝ)
    (P : Finset V → Prop) (hf : ∃ D, Dominates G D ∧ P D) : ℝ :=
  c * Fintype.card V - gamma G P hf

theorem deficit_le_propertyDeficit (G : SimpleGraph V) (Δ k : ℕ)
    (P : Finset V → Prop) (hL : ∀ D, DegenerateOn G k D → P D)
    (hf : ∃ D, Dominates G D ∧ P D) :
    deficit G Δ k ≤ propertyDeficit G (constant Δ k) P hf := by
  have h : (gamma G P hf : ℝ) ≤ gammaK G k := by
    exact_mod_cast property_gamma_le_gammaK G k P hL hf
  unfold deficit propertyDeficit
  linarith

theorem halfDeficit_le_propertyDeficit (G : SimpleGraph V) (k : ℕ)
    (P : Finset V → Prop) (hL : ∀ D, DegenerateOn G k D → P D)
    (hf : ∃ D, Dominates G D ∧ P D) :
    halfDeficit G k ≤ propertyDeficit G (1/2) P hf := by
  have h : (gamma G P hf : ℝ) ≤ gammaK G k := by
    exact_mod_cast property_gamma_le_gammaK G k P hL hf
  unfold halfDeficit propertyDeficit
  linarith

theorem propertyDeficit_le_epsilon (G : SimpleGraph V) (c ε : ℝ)
    (P : Finset V → Prop) (hf : ∃ D, Dominates G D ∧ P D)
    (hnear : (c-ε)*(Fintype.card V:ℝ) ≤ gamma G P hf) :
    propertyDeficit G c P hf ≤ ε*Fintype.card V := by
  unfold propertyDeficit
  nlinarith

end DirectionA
