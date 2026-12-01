import DirectionA.ExchangeDeletionAccounting

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem allocation_corona_deletion_exact {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ) :
    ∃ Z : Finset V, (Z.card : ℝ) ≤ exactStabilityConstant Δ k hlarge * deficit G Δ k ∧
      ∀ x : {v // v ∉ Z},
        ∃ m a : ℕ, a ∈ optimalParameters Δ k ∧ m + a = Δ + 1 ∧
          Nonempty (corona m a ≃g
            (G.induce {v | v ∉ Z}).induce {y | (G.induce {v | v ∉ Z}).Reachable x y}) := by
  classical
  obtain ⟨M, hM, hcomponents⟩ := exists_matching_corona_deletion K Δ k hΔ
  refine ⟨matchingStageDeletion K Δ k M, ?_, hcomponents⟩
  have hCandidate := eligible_good_deletion_exact K Δ k hlarge
  have hZ := matching_stage_deletion_from_candidate K Δ k hlarge hΔ M
    (exactExchangeCoefficient Δ k hlarge) hCandidate
  have hw := bad_core_cost_le_optimized_sum K Δ k hlarge hΔ
  have hm := outside_matching_cost_paid K Δ k hlarge hΔ M hM
  let L := ∑ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v)
  let T := selectionGap K k
  let R := deficit G Δ k - L - T
  let U := exactStabilityConstant Δ k hlarge
  have hL : 0 ≤ L := sum_nonneg (fun v hv => localLoss_nonneg Δ k _ _
    (card_pos.mpr (K.part_nonempty v hv)) (K.local_degree_bound Δ hΔ v hv))
  have hT : 0 ≤ T := selectionGap_nonneg K k
  have hR : 0 ≤ R := by
    have hb := allocation_budget K Δ k
    dsimp [R, L, T]
    linarith
  have h₁ := mul_le_mul_of_nonneg_right
    (show optimizedBadCoefficient Δ k hlarge ≤ U from le_max_left _ _) hL
  have h₂ := mul_le_mul_of_nonneg_right
    (show exactExchangeCoefficient Δ k hlarge ≤ U from (le_max_left _ _).trans (le_max_right _ _)) hT
  have h₃ := mul_le_mul_of_nonneg_right
    (show 2 * maximumGoodBlockSize Δ k / minimumAvoidProbability Δ k hlarge ≤ U from
      (le_max_right _ _).trans (le_max_right _ _)) hR
  change _ ≤ optimizedBadCoefficient Δ k hlarge * L at hw
  change _ ≤ (2 * maximumGoodBlockSize Δ k / minimumAvoidProbability Δ k hlarge) * R at hm
  dsimp [badCoreCost] at hw
  change _ ≤ _ + exactExchangeCoefficient Δ k hlarge * T + _ at hZ
  have hsum : L + T + R = deficit G Δ k := by dsimp [R]; ring
  have he : U * L + U * T + U * R = U * deficit G Δ k := by rw [← hsum]; ring
  linarith

theorem exists_corona_deletion_exact (G : SimpleGraph V) (Δ k : ℕ)
    (hno : NoIsolates G) (hΔ : MaxDegreeLE G Δ) (hlarge : 2 * k + 4 ≤ Δ) :
    ∃ Z : Finset V, (Z.card : ℝ) ≤ exactStabilityConstant Δ k hlarge * deficit G Δ k ∧
      ∀ x : {v // v ∉ Z},
        ∃ m a : ℕ, a ∈ optimalParameters Δ k ∧ m + a = Δ + 1 ∧
          Nonempty (corona m a ≃g
            (G.induce {v | v ∉ Z}).induce {y | (G.induce {v | v ∉ Z}).Reachable x y}) := by
  obtain ⟨K⟩ := exists_allocation G hno
  exact allocation_corona_deletion_exact K Δ k hlarge hΔ

theorem near_equality_corona_deletion_exact (G : SimpleGraph V) (Δ k : ℕ)
    (hno : NoIsolates G) (hΔ : MaxDegreeLE G Δ) (hlarge : 2 * k + 4 ≤ Δ)
    (ε : ℝ) (hnear : (constant Δ k - ε) * Fintype.card V ≤ (gammaK G k : ℝ)) :
    ∃ Z : Finset V, (Z.card : ℝ) ≤ exactStabilityConstant Δ k hlarge * ε * Fintype.card V ∧
      ∀ x : {v // v ∉ Z},
        ∃ m a : ℕ, a ∈ optimalParameters Δ k ∧ m + a = Δ + 1 ∧
          Nonempty (corona m a ≃g
            (G.induce {v | v ∉ Z}).induce {y | (G.induce {v | v ∉ Z}).Reachable x y}) := by
  obtain ⟨Z, hZ, hcomponents⟩ := exists_corona_deletion_exact G Δ k hno hΔ hlarge
  refine ⟨Z, hZ.trans ?_, hcomponents⟩
  have hd : deficit G Δ k ≤ ε * Fintype.card V := by unfold deficit; nlinarith [hnear]
  calc
    _ ≤ exactStabilityConstant Δ k hlarge * (ε * Fintype.card V) :=
      mul_le_mul_of_nonneg_left hd (exactStabilityConstant_nonneg Δ k hlarge)
    _ = _ := by ring

/-- The paper's concrete optimized graph deletion bound, with actual
surviving reachable components, rather than only a scalar calculation. -/
theorem exists_corona_deletion_six_one_exact (G : SimpleGraph V)
    (hno : NoIsolates G) (hΔ : MaxDegreeLE G 6) :
    ∃ Z : Finset V, (Z.card : ℝ) ≤ ((43200 : ℝ) / 7) * deficit G 6 1 ∧
      ∀ x : {v // v ∉ Z},
        ∃ m a : ℕ, a ∈ optimalParameters 6 1 ∧ m + a = 6 + 1 ∧
          Nonempty (corona m a ≃g
            (G.induce {v | v ∉ Z}).induce {y | (G.induce {v | v ∉ Z}).Reachable x y}) := by
  have hlarge : 2 * 1 + 4 ≤ 6 := by norm_num
  obtain ⟨Z, hZ, hcomponents⟩ := exists_corona_deletion_exact G 6 1 hno hΔ hlarge
  rw [exactStabilityConstant_six_one hlarge] at hZ
  exact ⟨Z, hZ, hcomponents⟩

end DirectionA
