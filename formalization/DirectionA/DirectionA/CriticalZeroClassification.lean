import DirectionA.CriticalZeroPart
import DirectionA.OrdinaryHalfEquality
import DirectionA.CriticalPrivatePairs

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem critical_zero_perfect_pairing {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) :
    Nonempty (PerfectPairing (G.induce (criticalZeroVertices K : Set V))) :=
  ordinary_half_exists_pairing _ (critical_zero_no_isolates K) (critical_zero_half_lower K hK k hMax heq)

theorem critical_zero_all_gammaK {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) (j : ℕ) :
    2*gammaK (G.induce (criticalZeroVertices K : Set V)) j =
      Fintype.card {x // x ∈ (criticalZeroVertices K : Set V)} :=
  ordinary_half_gammaK _ (critical_zero_no_isolates K) (critical_zero_half_lower K hK k hMax heq) j

/-- These are components of G[W0]. Separation from the positive external
vertices of the full original graph is a later, distinct step. -/
theorem critical_zero_component_models {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) :
    ∀ u : {x // x ∈ (criticalZeroVertices K : Set V)},
      HalfComponentModel ((G.induce (criticalZeroVertices K : Set V)).induce
        {z | (G.induce (criticalZeroVertices K : Set V)).Reachable u z}) (2*k+3) := by
  exact ordinary_half_model_classification _ (2*k+3) (by omega) (critical_zero_no_isolates K)
    (maxDegree_induce _ (2*k+3) hMax) (critical_zero_half_lower K hK k hMax heq)

/-- The core and zero-part conclusions start from graph hypotheses alone.
No clique partition, private-neighbor or zero-part model certificate is assumed. -/
theorem critical_equality_core_decomposition (G : SimpleGraph V) (k : ℕ)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) :
    ∃ K : Allocation G, IsLeastEdgeMinimumCore G K.C ∧ TwinEdges G K.C ∧
      (∀ v ∈ criticalPositiveCore K, (closedWithin G K.C v).card = 2*k+2 ∧
        Nonempty ((⊤ : SimpleGraph (Fin (2*k+2))) ≃g G.induce (closedWithin G K.C v : Set V)) ∧
        externalPrivateNeighbors G K.C v = K.part v ∧
        (∀ p ∈ K.part v, ∀ q ∈ K.part v, ¬ G.Adj p q)) ∧
      (∀ s ∈ criticalPositiveCore K, ∀ x ∈ criticalZeroVertices K, ¬ G.Adj s x) ∧
      (∀ j, 2*gammaK (G.induce (criticalZeroVertices K : Set V)) j =
        Fintype.card {x // x ∈ (criticalZeroVertices K : Set V)}) ∧
      (∀ u : {x // x ∈ (criticalZeroVertices K : Set V)},
        HalfComponentModel ((G.induce (criticalZeroVertices K : Set V)).induce
          {z | (G.induce (criticalZeroVertices K : Set V)).Reachable u z}) (2*k+3)) := by
  obtain ⟨K,hK⟩ := exists_least_edge_allocation G hno
  refine ⟨K,hK,critical_core_twin_edges K hK k hMax heq,?_,
    critical_positive_avoids_zero_vertices K hK k hMax heq,
    critical_zero_all_gammaK K hK k hMax heq,critical_zero_component_models K hK k hMax heq⟩
  intro v hv
  have hb := critical_positive_block K hK k hMax heq hv
  exact ⟨hb.1,clique_fin_iso G _ (2*k+2) hb.1 hb.2.2,
    critical_positive_private K hK k hMax heq hv,critical_positive_part_independent K hK k hMax heq hv⟩

end DirectionA
