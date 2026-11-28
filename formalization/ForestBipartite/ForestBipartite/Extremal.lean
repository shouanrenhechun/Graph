import ForestBipartite.Corona
import Mathlib.Algebra.Order.Archimedean.Real.Hom

namespace ForestBipartite
open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_forest_dominating (G : SimpleGraph V) :
    ∃ D : Finset V, ForestDominating G D := by
  classical
  obtain ⟨I, hI, hind, hdom⟩ := independent_completion G univ
  refine ⟨I, ⟨fun v hv => hdom v (mem_univ _) hv, ?_⟩⟩
  apply oneEarlier_forest (orderRank_injective (Fintype.equivFin V))
  intro v hv x hx y hy hvx hvy hrx hry
  exact (hind v hv x hx hvx).elim

theorem exists_forest_card (G : SimpleGraph V) :
    ∃ n : ℕ, ∃ D : Finset V, ForestDominating G D ∧ D.card = n := by
  obtain ⟨D, hD⟩ := exists_forest_dominating G
  exact ⟨D.card, D, hD, rfl⟩

theorem exists_bipartite_card (G : SimpleGraph V) :
    ∃ n : ℕ, ∃ D : Finset V, BipartiteDominating G D ∧ D.card = n := by
  obtain ⟨D, hD⟩ := exists_forest_dominating G
  exact ⟨D.card, D, forestDominating_bipartite hD, rfl⟩

noncomputable def gammaForest (G : SimpleGraph V) : ℕ := by
  classical exact Nat.find (exists_forest_card G)
noncomputable def gammaBip (G : SimpleGraph V) : ℕ := by
  classical exact Nat.find (exists_bipartite_card G)

theorem gammaForest_spec (G : SimpleGraph V) :
    ∃ D : Finset V, ForestDominating G D ∧ D.card = gammaForest G :=
  by classical exact Nat.find_spec (exists_forest_card G)

theorem gammaBip_spec (G : SimpleGraph V) :
    ∃ D : Finset V, BipartiteDominating G D ∧ D.card = gammaBip G :=
  by classical exact Nat.find_spec (exists_bipartite_card G)

theorem gammaForest_le {G : SimpleGraph V} {D : Finset V} (hD : ForestDominating G D) :
    gammaForest G ≤ D.card :=
  by classical exact Nat.find_min' (exists_forest_card G) ⟨D, hD, rfl⟩

theorem gammaBip_le {G : SimpleGraph V} {D : Finset V} (hD : BipartiteDominating G D) :
    gammaBip G ≤ D.card :=
  by classical exact Nat.find_min' (exists_bipartite_card G) ⟨D, hD, rfl⟩

theorem gammaBip_le_gammaForest (G : SimpleGraph V) : gammaBip G ≤ gammaForest G := by
  obtain ⟨D, hD, he⟩ := gammaForest_spec G
  rw [← he]
  exact gammaBip_le (forestDominating_bipartite hD)

theorem gamma_upper (G : SimpleGraph V) (Δ : ℕ)
    (hno : NoIsolates G) (hΔ : MaxDegreeLE G Δ) :
    (gammaForest G : ℝ) ≤ constant Δ * Fintype.card V := by
  obtain ⟨D, hD, hcard⟩ := forest_upper_bound G Δ hno hΔ
  have hle : (gammaForest G : ℝ) ≤ D.card := by exact_mod_cast gammaForest_le hD
  exact hle.trans hcard

theorem corona_gamma (k a : ℕ) (hk : 2 ≤ k) (ha : 1 ≤ a) :
    gammaBip (corona k a) = 2 + a * (k - 2) ∧
      gammaForest (corona k a) = 2 + a * (k - 2) := by
  have hupper := gammaForest_le (corona_witness k a hk)
  rw [card_coronaSet, card_firstTwo k hk] at hupper
  obtain ⟨D, hD, hDcard⟩ := gammaBip_spec (corona k a)
  have hlower := corona_lower k a hk ha hD
  have hle := gammaBip_le_gammaForest (corona k a)
  rw [Nat.mul_comm (k - 2) a] at hupper
  omega

/-- A universe-small bundled finite simple graph. The supremum below ranges
over all finite vertex types, not just graphs of a fixed order. -/
structure FiniteGraph where
  Vertex : Type
  fintype : Fintype Vertex
  decEq : DecidableEq Vertex
  graph : SimpleGraph Vertex

attribute [instance] FiniteGraph.fintype FiniteGraph.decEq

def Admissible (Δ : ℕ) (K : FiniteGraph) : Prop :=
  0 < Fintype.card K.Vertex ∧ NoIsolates K.graph ∧ MaxDegreeLE K.graph Δ

noncomputable def ratioSet (Δ : ℕ) (γ : FiniteGraph → ℕ) : Set ℝ :=
  {x | ∃ K : FiniteGraph, Admissible Δ K ∧ x = (γ K : ℝ) / Fintype.card K.Vertex}

noncomputable def cForest (Δ : ℕ) : ℝ :=
  sSup (ratioSet Δ fun K => gammaForest K.graph)

noncomputable def cBip (Δ : ℕ) : ℝ :=
  sSup (ratioSet Δ fun K => gammaBip K.graph)

theorem ratioSet_upper (Δ : ℕ) (K : FiniteGraph) (hK : Admissible Δ K) :
    (gammaForest K.graph : ℝ) / Fintype.card K.Vertex ≤ constant Δ ∧
      (gammaBip K.graph : ℝ) / Fintype.card K.Vertex ≤ constant Δ := by
  have hpos : (0 : ℝ) < Fintype.card K.Vertex := by exact_mod_cast hK.1
  have hF := (div_le_iff₀ hpos).mpr (gamma_upper K.graph Δ hK.2.1 hK.2.2)
  refine ⟨hF, ?_⟩
  have hB : (gammaBip K.graph : ℝ) ≤ gammaForest K.graph := by
    exact_mod_cast gammaBip_le_gammaForest K.graph
  exact (div_le_div_of_nonneg_right hB hpos.le).trans hF

theorem exists_sharp_graph (Δ : ℕ) (hΔ : 4 ≤ Δ) :
    ∃ K : FiniteGraph, Admissible Δ K ∧
      (gammaForest K.graph : ℝ) / Fintype.card K.Vertex = constant Δ ∧
      (gammaBip K.graph : ℝ) / Fintype.card K.Vertex = constant Δ ∧
      K.graph.Connected ∧ ∃ v, degreeIn K.graph univ v = Δ := by
  obtain ⟨a, ha, hopt⟩ := exists_optimal Δ hΔ
  obtain ⟨ha1, haΔ⟩ := mem_Icc.mp ha
  let k := Δ - a + 1
  have hk : 3 ≤ k := by dsimp [k]; omega
  let K : FiniteGraph := ⟨CoronaVertex k a, inferInstance, inferInstance, corona k a⟩
  have hdeg : k - 1 + a = Δ := by dsimp [k]; omega
  have hK : Admissible Δ K := by
    refine ⟨?_, corona_no_isolates k a ha1, ?_⟩
    · change 0 < Fintype.card (CoronaVertex k a)
      rw [corona_order]
      positivity
    · have hh := (corona_max_degree k a (by omega)).1
      rwa [hdeg] at hh
  have hratio : ((2 + a * (k - 2) : ℕ) : ℝ) / (k * (a + 1) : ℕ) = candidate Δ a := by
    have hkr : (k : ℝ) = (Δ : ℝ) - a + 1 := by
      dsimp [k]
      rw [Nat.cast_add, Nat.cast_sub (by omega : a ≤ Δ)]
      norm_num
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ k)]
    push_cast
    rw [hkr]
    unfold candidate
    ring
  refine ⟨K, hK, ?_, ?_, corona_connected k a (by omega), ?_⟩
  · change (gammaForest (corona k a) : ℝ) / Fintype.card (CoronaVertex k a) = _
    rw [(corona_gamma k a (by omega) ha1).2, corona_order, hratio, hopt]
  · change (gammaBip (corona k a) : ℝ) / Fintype.card (CoronaVertex k a) = _
    rw [(corona_gamma k a (by omega) ha1).1, corona_order, hratio, hopt]
  · have hh := (corona_max_degree k a (by omega)).2
    rwa [hdeg] at hh

theorem supremum_eq_of_sharp (S : Set ℝ) (C : ℝ)
    (hupper : ∀ x ∈ S, x ≤ C) (hsharp : C ∈ S) : sSup S = C := by
  have hbd : BddAbove S := ⟨C, hupper⟩
  exact le_antisymm (csSup_le ⟨C, hsharp⟩ hupper) (le_csSup hbd hsharp)

/-- The paper's exact supremum theorem, for every maximum-degree parameter
`Δ ≥ 4`. No core, selection, or extremal assertion is a hypothesis. -/
theorem main_exact_constant (Δ : ℕ) (hΔ : 4 ≤ Δ) :
    cForest Δ = constant Δ ∧ cBip Δ = constant Δ := by
  obtain ⟨K, hK, hF, hB, hconn, hdeg⟩ := exists_sharp_graph Δ hΔ
  constructor
  · unfold cForest
    apply supremum_eq_of_sharp
    · rintro x ⟨L, hL, rfl⟩
      exact (ratioSet_upper Δ L hL).1
    · exact ⟨K, hK, hF.symm⟩
  · unfold cBip
    apply supremum_eq_of_sharp
    · rintro x ⟨L, hL, rfl⟩
      exact (ratioSet_upper Δ L hL).2
    · exact ⟨K, hK, hB.symm⟩

end ForestBipartite
