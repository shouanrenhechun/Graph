import DirectionA.OrdinaryDeficitDeletion
import DirectionA.NoncriticalDeficitTransfer

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Improved H.11: an actual deletion set, paid by 6(Delta-1) times the
actual k-degenerate deficit, with real surviving component model isomorphisms. -/
theorem exists_noncritical_model_deletion (G : SimpleGraph V) (Δ k : ℕ)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G Δ) (hΔ : 2 ≤ Δ) (hhalf : Δ ≤ 2*k+2) :
    ∃ X : Finset V, (X.card:ℝ) ≤ 6*((Δ:ℝ)-1)*halfDeficit G k ∧
      HalfModelAfterDeletion G X Δ := by
  obtain ⟨X,hX,hm⟩ := exists_ordinary_model_deletion G Δ (by omega) hno hMax
  have ht := noncritical_ordinary_deficit_transfer G Δ k hno hMax hΔ hhalf
  refine ⟨X,?_,hm⟩
  nlinarith

theorem near_half_noncritical_model_deletion (G : SimpleGraph V) (Δ k : ℕ)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G Δ) (hΔ : 2 ≤ Δ) (hhalf : Δ ≤ 2*k+2)
    (ε : ℝ) (hnear : (1/2-ε)*(Fintype.card V:ℝ) ≤ gammaK G k) :
    ∃ X : Finset V, (X.card:ℝ) ≤ 6*((Δ:ℝ)-1)*ε*Fintype.card V ∧
      HalfModelAfterDeletion G X Δ := by
  obtain ⟨X,hX,hm⟩ := exists_ordinary_model_deletion G Δ (by omega) hno hMax
  have ht := near_half_ordinary_deficit_transfer G Δ k hno hMax hΔ hhalf ε hnear
  refine ⟨X,?_,hm⟩
  nlinarith

theorem degree_one_ordinary_deficit_zero (G : SimpleGraph V)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G 1) : ordinaryDeficit G = 0 := by
  obtain ⟨K,hK⟩ := exists_least_edge_allocation G hno
  have hz : (∑ c ∈ K.C, ((K.part c).card-(1:ℝ))) = 0 := by
    apply sum_eq_zero
    intro c hc
    have hb := K.local_degree_bound 1 hMax c hc
    have hp := card_pos.mpr (K.part_nonempty c hc)
    have he : (K.part c).card = 1 := by omega
    simp [he]
  rw [allocation_weight_sum,minimum_core_card_eq_gammaOrd hK.1] at hz
  unfold ordinaryDeficit
  linarith

/-- Includes the degree-one boundary: the same coefficient vanishes there,
so the actual deletion set is empty. -/
theorem exists_half_range_noncritical_deletion (G : SimpleGraph V) (Δ k : ℕ)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G Δ) (hΔ : 1 ≤ Δ) (hhalf : Δ ≤ 2*k+2) :
    ∃ X : Finset V, (X.card:ℝ) ≤ 6*((Δ:ℝ)-1)*halfDeficit G k ∧
      HalfModelAfterDeletion G X Δ := by
  by_cases he : Δ = 1
  · subst Δ
    obtain ⟨X,hX,hm⟩ := exists_ordinary_model_deletion G 1 (by omega) hno hMax
    rw [degree_one_ordinary_deficit_zero G hno hMax] at hX
    refine ⟨X,?_,hm⟩
    simpa using hX
  · exact exists_noncritical_model_deletion G Δ k hno hMax (by omega) hhalf

theorem near_half_range_noncritical_deletion (G : SimpleGraph V) (Δ k : ℕ)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G Δ) (hΔ : 1 ≤ Δ) (hhalf : Δ ≤ 2*k+2)
    (ε : ℝ) (hnear : (1/2-ε)*(Fintype.card V:ℝ) ≤ gammaK G k) :
    ∃ X : Finset V, (X.card:ℝ) ≤ 6*((Δ:ℝ)-1)*ε*Fintype.card V ∧
      HalfModelAfterDeletion G X Δ := by
  by_cases he : Δ = 1
  · subst Δ
    obtain ⟨X,hX,hm⟩ := exists_half_range_noncritical_deletion G 1 k hno hMax hΔ hhalf
    refine ⟨X,?_,hm⟩
    simpa using hX
  · exact near_half_noncritical_model_deletion G Δ k hno hMax (by omega) hhalf ε hnear

end DirectionA
