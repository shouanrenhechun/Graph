import DirectionA.SampledMatchingBudget

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem outside_matching_deficit_budget {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ) (M : Finset (V × V))
    (hM : IsOutsideMatching G (remainingOutside K Δ k) M) :
    (∑ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v)) + selectionGap K k +
      minimumAvoidProbability Δ k hlarge * M.card ≤ deficit G Δ k := by
  classical
  apply sampled_matching_deficit_budget K Δ k hlarge hΔ M hM.1 (fun e he => (hM.2 e he).2.2)
  · intro e he
    exact ⟨(mem_sdiff.mp (hM.2 e he).1).1, (mem_sdiff.mp (hM.2 e he).2.1).1⟩
  · intro e he
    exact ⟨(mem_sdiff.mp (hM.2 e he).1).2, (mem_sdiff.mp (hM.2 e he).2.1).2⟩

theorem outside_matching_cost_paid {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ) (M : Finset (V × V))
    (hM : IsOutsideMatching G (remainingOutside K Δ k) M) :
    2 * (maximumGoodBlockSize Δ k : ℝ) * M.card ≤
      (2 * maximumGoodBlockSize Δ k / minimumAvoidProbability Δ k hlarge) *
        (deficit G Δ k -
          (∑ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v)) - selectionGap K k) := by
  have hb := outside_matching_deficit_budget K Δ k hlarge hΔ M hM
  have hp : 0 < minimumAvoidProbability Δ k hlarge :=
    lt_trans (by norm_num) (minimumAvoidProbability_gt_quarter Δ k hlarge)
  have hq : (M.card : ℝ) ≤ (deficit G Δ k -
      (∑ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v)) - selectionGap K k) /
        minimumAvoidProbability Δ k hlarge := by
    apply (le_div_iff₀ hp).mpr
    linarith
  have hm := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2 * (maximumGoodBlockSize Δ k : ℝ))
  simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hm

/-- The concrete deletion certificate now pays its entire matching-stage cost
using the shared deficit budget; no uncontrolled matching cardinality remains.
The final optimization of the other coefficients is a separate unfinished step. -/
theorem exists_corona_deletion_with_paid_matching {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ) :
    ∃ Z : Finset V,
      ((Z.card : ℝ) ≤
        (∑ b ∈ badCores K Δ k, (((K.part b).card : ℝ) + 1 +
          (goodSizeCap Δ k : ℝ) * goodDegreeBound Δ k * degreeIn G K.C b +
          (maximumGoodBlockSize Δ k : ℝ) * ((Δ : ℝ) - degreeIn G K.C b - (K.part b).card))) +
        32 * (Δ : ℝ)^6 * selectionGap K k +
        (2 * maximumGoodBlockSize Δ k / minimumAvoidProbability Δ k hlarge) *
          (deficit G Δ k -
            (∑ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v)) - selectionGap K k)) ∧
      ∀ x : {v // v ∉ Z},
        ∃ m a : ℕ, a ∈ optimalParameters Δ k ∧ m + a = Δ + 1 ∧
          Nonempty (corona m a ≃g
            (G.induce {v | v ∉ Z}).induce {y | (G.induce {v | v ∉ Z}).Reachable x y}) := by
  obtain ⟨M, hM, hbound, hcomponents⟩ := exists_corona_deletion_with_matching_cost K Δ k hlarge hΔ
  refine ⟨matchingStageDeletion K Δ k M, ?_, hcomponents⟩
  have hm := outside_matching_cost_paid K Δ k hlarge hΔ M hM
  linarith

end DirectionA
