import DirectionA.CriticalFinalComponents
import DirectionA.CriticalCrossDeletion

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def criticalFinalDeletion {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (M : Finset (V × V)) : Finset V :=
  criticalMatchingStageDeletion K k M ∪ criticalCrossDeletion K k

noncomputable def criticalStabilityCoefficient (k : ℕ) : ℝ :=
  criticalPositiveStageCoefficient k +
    3*(2*(k:ℝ)+2)^2*(1+criticalPurificationCoefficient k/2)

theorem criticalStabilityCoefficient_nonneg (k : ℕ) : 0 ≤ criticalStabilityCoefficient k := by
  have hpos : 0 ≤ criticalPositiveStageCoefficient k := by
    have ha : 0 ≤ criticalLocalCoefficient k := by unfold criticalLocalCoefficient; positivity
    exact ha.trans (le_max_left _ _)
  have hp := criticalPurificationCoefficient_nonneg k
  unfold criticalStabilityCoefficient
  positivity

theorem critical_final_deletion_budget {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hk : 1 ≤ k) (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G (2*k+3))
    (M : Finset (V × V)) (hM : IsOutsideMatching G (criticalCleanOutside K k) M) :
    ((criticalFinalDeletion K k M).card:ℝ) ≤ criticalStabilityCoefficient k*halfDeficit G k := by
  have hp := critical_matching_stage_budget K k hk hK hMax M hM.1
    (fun e he => (hM.2 e he).2.2) (fun e he => ⟨(hM.2 e he).1,(hM.2 e he).2.1⟩)
  have hc : ((criticalCrossDeletion K k).card:ℝ) ≤ 3*(2*(k:ℝ)+2)^2*
      halfDeficit (G.induce {v | v ∉ criticalPurificationDeletion K k}) k := by
    nlinarith [critical_cross_deletion_budget K k hK hMax]
  have hr := (critical_purification_remaining_deficit K k hk hK hMax).2.2
  have hm := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 3*(2*(k:ℝ)+2)^2)
  have hcard : ((criticalFinalDeletion K k M).card:ℝ) ≤
      (criticalMatchingStageDeletion K k M).card + (criticalCrossDeletion K k).card := by
    exact_mod_cast card_union_le (criticalMatchingStageDeletion K k M) (criticalCrossDeletion K k)
  unfold criticalStabilityCoefficient
  nlinarith

/-- Complete critical k>=1 actual deletion theorem. The target consists
only of genuine remaining-component models and explicit graph isomorphisms. -/
theorem exists_critical_model_deletion (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G (2*k+3)) :
    ∃ X : Finset V, (X.card:ℝ) ≤ criticalStabilityCoefficient k*halfDeficit G k ∧
      ∀ x : {v // v ∉ X}, CriticalComponentModel ((G.induce {v | v ∉ X}).induce
        {z | (G.induce {v | v ∉ X}).Reachable x z}) k := by
  obtain ⟨K,hK⟩ := exists_least_edge_allocation G hno
  obtain ⟨M,hM,_,hpositive⟩ := exists_critical_positive_matching_deletion K k hk hK hMax
  let X := criticalFinalDeletion K k M
  have hbase : criticalPurificationDeletion K k ⊆ X :=
    fun _ hh => mem_union_left _ (mem_union_left _ hh)
  have hzero : Disjoint (criticalZeroVertices K) X := Finset.disjoint_union_right.mpr
    ⟨critical_matching_zero_preserved K k M,critical_cross_zero_preserved K k⟩
  have hwhole : CriticalWholeBlocks K k X := by
    intro c hc x hx hxkeep
    have hxM : x ∉ criticalMatchingStageDeletion K k M := fun hh => hxkeep (mem_union_left _ hh)
    have hxC : x ∉ criticalCrossDeletion K k := fun hh => hxkeep (mem_union_right _ hh)
    have hm := critical_matching_whole_block_retained K k M c hc hx hxM
    have hc' : Disjoint (fullBlock K c.val) (criticalCrossDeletion K k) := by
      rcases critical_cross_blocks_whole K k c hc with hall | hdis
      · exact (hxC (hall hx)).elim
      · exact hdis
    exact Finset.disjoint_union_right.mpr ⟨hm,hc'⟩
  refine ⟨X,critical_final_deletion_budget K k hk hK hMax M hM,?_⟩
  apply critical_final_component_models K k hK hMax X hbase hzero hwhole
  · intro q hq hqkeep r hr hrkeep
    exact hpositive q hq (fun hh => hqkeep (mem_union_left _ hh))
      r hr (fun hh => hrkeep (mem_union_left _ hh))
  · intro q hq hqkeep z hz
    exact critical_cross_remaining_separated K k hq (fun hh => hqkeep (mem_union_right _ hh)) hz

theorem near_half_critical_model_deletion (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G (2*k+3))
    (ε : ℝ) (hnear : (1/2-ε)*(Fintype.card V:ℝ) ≤ gammaK G k) :
    ∃ X : Finset V, (X.card:ℝ) ≤ criticalStabilityCoefficient k*ε*Fintype.card V ∧
      ∀ x : {v // v ∉ X}, CriticalComponentModel ((G.induce {v | v ∉ X}).induce
        {z | (G.induce {v | v ∉ X}).Reachable x z}) k := by
  obtain ⟨X,hX,hm⟩ := exists_critical_model_deletion G k hk hno hMax
  refine ⟨X,hX.trans ?_,hm⟩
  have hb : halfDeficit G k ≤ ε*Fintype.card V := by unfold halfDeficit; nlinarith
  have hh := mul_le_mul_of_nonneg_left hb (criticalStabilityCoefficient_nonneg k)
  simpa only [mul_assoc] using hh

theorem criticalStabilityCoefficient_one : criticalStabilityCoefficient 1 = 81048 := by
  norm_num [criticalStabilityCoefficient,criticalPositiveStageCoefficient_one,criticalPurificationCoefficient_one]

theorem exists_critical_model_deletion_five_one (G : SimpleGraph V)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G 5) :
    ∃ X : Finset V, (X.card:ℝ) ≤ 81048*halfDeficit G 1 ∧
      ∀ x : {v // v ∉ X}, CriticalComponentModel ((G.induce {v | v ∉ X}).induce
        {z | (G.induce {v | v ∉ X}).Reachable x z}) 1 := by
  simpa only [criticalStabilityCoefficient_one] using exists_critical_model_deletion G 1 (by omega) hno hMax

end DirectionA
