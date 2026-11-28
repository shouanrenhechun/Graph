import ForestBipartite.LowDegrees

/-! Public theorem statements matching Theorem 1.1 of the paper. -/

namespace ForestBipartite
open Finset

noncomputable def paperMaximum (Δ : ℕ) (hΔ : 4 ≤ Δ) : ℝ :=
  (Icc 1 (Δ - 2)).sup' ⟨1, mem_Icc.mpr ⟨by omega, by omega⟩⟩ (candidate Δ)

theorem constant_eq_paperMaximum (Δ : ℕ) (hΔ : 4 ≤ Δ) :
    constant Δ = paperMaximum Δ hΔ := by
  obtain ⟨a, ha, he⟩ := exists_optimal Δ hΔ
  apply le_antisymm
  · rw [← he]
    exact Finset.le_sup' (candidate Δ) ha
  · exact Finset.sup'_le _ _ fun a ha => candidate_le_constant Δ a ha

/-- Theorem 1.1, formula (2), with exactly the paper's finite maximum. -/
theorem theorem_1_1_max (Δ : ℕ) (hΔ : 4 ≤ Δ) :
    cForest Δ = paperMaximum Δ hΔ ∧ cBip Δ = paperMaximum Δ hΔ := by
  have h := main_exact_constant Δ hΔ
  rw [constant_eq_paperMaximum Δ hΔ] at h
  exact h

/-- Theorem 1.1, formulas (3)--(4): the explicit ceiling parameter is
admissible and both actual supremum constants equal its candidate value. -/
theorem theorem_1_1_closed_form (Δ : ℕ) (hΔ : 4 ≤ Δ) :
    optimalParameter Δ ∈ Icc 1 (Δ - 2) ∧
      cForest Δ = candidate Δ (optimalParameter Δ) ∧
      cBip Δ = candidate Δ (optimalParameter Δ) :=
  ⟨optimalParameter_bounds Δ hΔ, main_closed_form Δ hΔ⟩

noncomputable def restrictedRatios (Δ : ℕ) (γ : FiniteGraph → ℕ)
    (P : FiniteGraph → Prop) : Set ℝ :=
  {x | ∃ K : FiniteGraph, Admissible Δ K ∧ P K ∧
    x = (γ K : ℝ) / Fintype.card K.Vertex}

theorem restricted_constants (Δ : ℕ) (hΔ : 4 ≤ Δ) (P : FiniteGraph → Prop)
    (hP : ∀ K : FiniteGraph, K.graph.Connected →
      (∃ v, degreeIn K.graph univ v = Δ) → P K) :
    sSup (restrictedRatios Δ (fun K => gammaForest K.graph) P) = constant Δ ∧
      sSup (restrictedRatios Δ (fun K => gammaBip K.graph) P) = constant Δ := by
  obtain ⟨K, hK, hF, hB, hconn, hdeg⟩ := exists_sharp_graph Δ hΔ
  constructor
  · apply supremum_eq_of_sharp
    · rintro x ⟨L, hL, hPL, rfl⟩
      exact (ratioSet_upper Δ L hL).1
    · exact ⟨K, hK, hP K hconn hdeg, hF.symm⟩
  · apply supremum_eq_of_sharp
    · rintro x ⟨L, hL, hPL, rfl⟩
      exact (ratioSet_upper Δ L hL).2
    · exact ⟨K, hK, hP K hconn hdeg, hB.symm⟩

theorem connected_constants (Δ : ℕ) (hΔ : 4 ≤ Δ) :
    sSup (restrictedRatios Δ (fun K => gammaForest K.graph)
      (fun K => K.graph.Connected)) = constant Δ ∧
    sSup (restrictedRatios Δ (fun K => gammaBip K.graph)
      (fun K => K.graph.Connected)) = constant Δ :=
  restricted_constants Δ hΔ _ (fun _ hc _ => hc)

theorem exact_degree_constants (Δ : ℕ) (hΔ : 4 ≤ Δ) :
    sSup (restrictedRatios Δ (fun K => gammaForest K.graph)
      (fun K => ∃ v, degreeIn K.graph univ v = Δ)) = constant Δ ∧
    sSup (restrictedRatios Δ (fun K => gammaBip K.graph)
      (fun K => ∃ v, degreeIn K.graph univ v = Δ)) = constant Δ :=
  restricted_constants Δ hΔ _ (fun _ _ hd => hd)

end ForestBipartite
