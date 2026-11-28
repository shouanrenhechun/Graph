import ForestBipartite.Optimization
import Mathlib.Tactic.IntervalCases

namespace ForestBipartite
open Finset

theorem constant_eq_of_candidates (Δ : ℕ) (C : ℝ)
    (hlower : C ≤ constant Δ) (hhalf : (1 : ℝ) / 2 ≤ C)
    (hupper : ∀ a ∈ Icc 1 (Δ - 2), candidate Δ a ≤ C) : constant Δ = C := by
  classical
  apply le_antisymm _ hlower
  apply Finset.max'_le
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact hhalf
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact hupper a ha

theorem constant_four : constant 4 = (1 : ℝ) / 2 := by
  apply constant_eq_of_candidates 4 (1 / 2) (half_le_constant 4) le_rfl
  intro a ha
  have hlo : 1 ≤ a := (mem_Icc.mp ha).1
  have hhi : a ≤ 2 := by have h := (mem_Icc.mp ha).2; omega
  interval_cases a <;> norm_num [candidate]

theorem constant_six : constant 6 = (8 : ℝ) / 15 := by
  apply constant_eq_of_candidates
  · have hh := candidate_le_constant 6 2 (by norm_num)
    norm_num [candidate] at hh
    exact hh
  · norm_num
  · intro a ha
    have hlo : 1 ≤ a := (mem_Icc.mp ha).1
    have hhi : a ≤ 4 := by have h := (mem_Icc.mp ha).2; omega
    interval_cases a <;> norm_num [candidate]

theorem constant_twelve : constant 12 = (2 : ℝ) / 3 := by
  apply constant_eq_of_candidates
  · have hh := candidate_le_constant 12 4 (by norm_num)
    norm_num [candidate] at hh
    exact hh
  · norm_num
  · intro a ha
    have hlo : 1 ≤ a := (mem_Icc.mp ha).1
    have hhi : a ≤ 10 := by have h := (mem_Icc.mp ha).2; omega
    interval_cases a <;> norm_num [candidate]

theorem gamma_six : cForest 6 = (8 : ℝ) / 15 ∧ cBip 6 = (8 : ℝ) / 15 := by
  rw [← constant_six]
  exact main_exact_constant 6 (by norm_num)

theorem edge_graph_gammas :
    gammaForest (corona 1 1) = 1 ∧ gammaBip (corona 1 1) = 1 := by
  classical
  let D : Finset (CoronaVertex 1 1) := {(0, none)}
  have hFD : ForestDominating (corona 1 1) D := by
    constructor
    · rintro ⟨i, x⟩ hv
      fin_cases i
      cases x with
      | none => exact (hv (mem_singleton.mpr rfl)).elim
      | some j => exact ⟨(0, none), mem_singleton_self _, rfl⟩
    · apply oneEarlier_forest (orderRank_injective (Fintype.equivFin (CoronaVertex 1 1)))
      intro v hv x hx y hy hvx hvy hrx hry
      exact (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
  have hupper : gammaForest (corona 1 1) ≤ 1 := by
    simpa [D] using gammaForest_le hFD
  obtain ⟨B, hB, hBc⟩ := gammaBip_spec (corona 1 1)
  have hBne : B.Nonempty := by
    by_contra hn
    have he : B = ∅ := not_nonempty_iff_eq_empty.mp hn
    obtain ⟨u, hu, hadj⟩ := hB.1 (0, none) (by simp [he])
    simpa [he] using hu
  have hpos : 0 < gammaBip (corona 1 1) := by
    rw [← hBc]
    exact card_pos.mpr hBne
  have hle := gammaBip_le_gammaForest (corona 1 1)
  omega

theorem edge_graph_admissible (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    Admissible Δ ⟨CoronaVertex 1 1, inferInstance, inferInstance, corona 1 1⟩ := by
  refine ⟨?_, corona_no_isolates 1 1 (by norm_num), ?_⟩
  · change 0 < Fintype.card (CoronaVertex 1 1)
    rw [corona_order]
    norm_num
  ·
    rintro ⟨i, x⟩
    cases x with
    | none => rw [corona_core_degree]; omega
    | some j => rw [corona_leaf_degree]; omega

theorem small_exact_constant (Δ : ℕ) (hΔ1 : 1 ≤ Δ) (hΔ3 : Δ ≤ 3) :
    cForest Δ = (1 : ℝ) / 2 ∧ cBip Δ = (1 : ℝ) / 2 := by
  let K : FiniteGraph := ⟨CoronaVertex 1 1, inferInstance, inferInstance, corona 1 1⟩
  have hK := edge_graph_admissible Δ hΔ1
  have hF : (gammaForest K.graph : ℝ) / Fintype.card K.Vertex = (1 : ℝ) / 2 := by
    change (gammaForest (corona 1 1) : ℝ) / Fintype.card (CoronaVertex 1 1) = _
    rw [edge_graph_gammas.1, corona_order]
    norm_num
  have hB : (gammaBip K.graph : ℝ) / Fintype.card K.Vertex = (1 : ℝ) / 2 := by
    change (gammaBip (corona 1 1) : ℝ) / Fintype.card (CoronaVertex 1 1) = _
    rw [edge_graph_gammas.2, corona_order]
    norm_num
  have hupper : ∀ L : FiniteGraph, Admissible Δ L →
      (gammaForest L.graph : ℝ) / Fintype.card L.Vertex ≤ (1 : ℝ) / 2 ∧
      (gammaBip L.graph : ℝ) / Fintype.card L.Vertex ≤ (1 : ℝ) / 2 := by
    intro L hL
    have hL4 : Admissible 4 L := ⟨hL.1, hL.2.1, fun v => (hL.2.2 v).trans (by omega)⟩
    simpa only [constant_four] using ratioSet_upper 4 L hL4
  constructor
  · unfold cForest
    apply supremum_eq_of_sharp
    · rintro x ⟨L, hL, rfl⟩
      exact (hupper L hL).1
    · exact ⟨K, hK, hF.symm⟩
  · unfold cBip
    apply supremum_eq_of_sharp
    · rintro x ⟨L, hL, rfl⟩
      exact (hupper L hL).2
    · exact ⟨K, hK, hB.symm⟩

end ForestBipartite
