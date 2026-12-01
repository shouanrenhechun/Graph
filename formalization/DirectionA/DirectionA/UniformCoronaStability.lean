import DirectionA.LocalLossArithmetic

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def badCoreCost (Δ k a d : ℕ) : ℝ :=
  (a : ℝ) + 1 + (goodSizeCap Δ k : ℝ) * goodDegreeBound Δ k * d +
    (maximumGoodBlockSize Δ k : ℝ) * ((Δ : ℝ) - d - a)

theorem goodSizeCap_le (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) : goodSizeCap Δ k ≤ Δ := by
  have ha := optimal_parameter_bounds Δ k _ hlarge (minimum_optimal_parameter Δ k hlarge)
  have hc := goodSizeCap_le_successor Δ k hlarge
  omega

theorem badCoreCost_le_cubic (Δ k a d : ℕ) (hlarge : 2 * k + 4 ≤ Δ)
    (ha : 1 ≤ a) (hd : d + a ≤ Δ) : badCoreCost Δ k a d ≤ 2 * (Δ : ℝ)^3 := by
  have hA : (goodSizeCap Δ k : ℝ) ≤ Δ := by exact_mod_cast goodSizeCap_le Δ k hlarge
  have hD : (goodDegreeBound Δ k : ℝ) ≤ Δ := by
    exact_mod_cast (good_uniform_parameter_bounds Δ k hlarge).2.1
  have hM : (maximumGoodBlockSize Δ k : ℝ) ≤ (Δ : ℝ)^2 := by
    exact_mod_cast maximumGoodBlockSize_le_square Δ k hlarge
  have hAD : (goodSizeCap Δ k : ℝ) * goodDegreeBound Δ k ≤ (Δ : ℝ)^2 := by
    simpa only [pow_two] using mul_le_mul hA hD (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hdR : (d : ℝ) + a ≤ Δ := by exact_mod_cast hd
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hΔ : (4 : ℝ) ≤ Δ := by exact_mod_cast (by omega : 4 ≤ Δ)
  have h₁ := mul_le_mul_of_nonneg_right hAD (Nat.cast_nonneg d : (0 : ℝ) ≤ d)
  have h₂ := mul_le_mul_of_nonneg_right hM (by linarith : 0 ≤ (Δ : ℝ) - d - a)
  have h₃ : (Δ : ℝ) + 1 ≤ (Δ : ℝ)^3 := by
    have hs : (4 : ℝ) ≤ (Δ : ℝ)^2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℝ) ≤ Δ)
    nlinarith
  unfold badCoreCost
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hm := mul_nonneg (sq_nonneg (Δ : ℝ)) ha0
  nlinarith

theorem badCoreCost_le_localLoss (Δ k a d : ℕ) (hlarge : 2 * k + 4 ≤ Δ)
    (ha : 1 ≤ a) (hd : d + a ≤ Δ) (hpos : 0 < localLoss Δ k a d) :
    badCoreCost Δ k a d ≤ 4 * (Δ : ℝ)^6 * localLoss Δ k a d := by
  have hc := badCoreCost_le_cubic Δ k a d hlarge ha hd
  have hl := one_le_scaled_positive_localLoss Δ k a d hlarge ha hd hpos
  have hh := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2 * (Δ : ℝ)^3)
  calc
    _ ≤ 2 * (Δ : ℝ)^3 := hc
    _ ≤ (2 * (Δ : ℝ)^3) * (2 * (Δ : ℝ)^3 * localLoss Δ k a d) := by simpa using hh
    _ = _ := by ring

theorem bad_core_cost_le_localLoss_sum {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ) :
    (∑ b ∈ badCores K Δ k, badCoreCost Δ k (K.part b).card (degreeIn G K.C b)) ≤
      4 * (Δ : ℝ)^6 * (∑ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v)) := by
  classical
  have hl : ∀ v ∈ K.C, 0 ≤ localLoss Δ k (K.part v).card (degreeIn G K.C v) := by
    intro v hv
    exact localLoss_nonneg Δ k _ _ (card_pos.mpr (K.part_nonempty v hv)) (K.local_degree_bound Δ hΔ v hv)
  have hp : ∀ b ∈ badCores K Δ k,
      badCoreCost Δ k (K.part b).card (degreeIn G K.C b) ≤
        4 * (Δ : ℝ)^6 * localLoss Δ k (K.part b).card (degreeIn G K.C b) := by
    intro b hb
    obtain ⟨hbC, hbad⟩ := mem_filter.mp hb
    have ha := card_pos.mpr (K.part_nonempty b hbC)
    have hd := K.local_degree_bound Δ hΔ b hbC
    have hn : localLoss Δ k (K.part b).card (degreeIn G K.C b) ≠ 0 :=
      fun hz => hbad ((localLoss_eq_zero_iff Δ k _ _ hlarge ha hd).mp hz)
    exact badCoreCost_le_localLoss Δ k _ _ hlarge ha hd (lt_of_le_of_ne (hl b hbC) (Ne.symm hn))
  have hs := sum_le_sum hp
  rw [← mul_sum] at hs
  have hsub : (∑ b ∈ badCores K Δ k, localLoss Δ k (K.part b).card (degreeIn G K.C b)) ≤
      ∑ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun v hv _ => hl v hv)
  exact hs.trans (mul_le_mul_of_nonneg_left hsub (by positivity))

theorem matching_coefficient_le (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) :
    2 * (maximumGoodBlockSize Δ k : ℝ) / minimumAvoidProbability Δ k hlarge ≤ 32 * (Δ : ℝ)^6 := by
  have hp := minimumAvoidProbability_gt_quarter Δ k hlarge
  have hp0 : 0 < minimumAvoidProbability Δ k hlarge := by linarith
  have hM : (maximumGoodBlockSize Δ k : ℝ) ≤ (Δ : ℝ)^2 := by
    exact_mod_cast maximumGoodBlockSize_le_square Δ k hlarge
  have hc : 2 * (maximumGoodBlockSize Δ k : ℝ) / minimumAvoidProbability Δ k hlarge ≤ 8 * (Δ : ℝ)^2 := by
    apply (div_le_iff₀ hp0).mpr
    nlinarith [sq_nonneg (Δ : ℝ)]
  have hΔ : (1 : ℝ) ≤ Δ := by exact_mod_cast (by omega : 1 ≤ Δ)
  have hpow : (Δ : ℝ)^2 ≤ (Δ : ℝ)^6 := by
    exact pow_le_pow_right₀ hΔ (by omega : 2 ≤ 6)
  exact hc.trans (by nlinarith [sq_nonneg ((Δ : ℝ)^3)])

/-- Uniform quantitative stability for the actual graph: the same deletion set
has the sixth-power deficit bound and genuine optimal-corona components. -/
theorem allocation_corona_deletion_sixth_power {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ) :
    ∃ Z : Finset V, (Z.card : ℝ) ≤ 32 * (Δ : ℝ)^6 * deficit G Δ k ∧
      ∀ x : {v // v ∉ Z},
        ∃ m a : ℕ, a ∈ optimalParameters Δ k ∧ m + a = Δ + 1 ∧
          Nonempty (corona m a ≃g
            (G.induce {v | v ∉ Z}).induce {y | (G.induce {v | v ∉ Z}).Reachable x y}) := by
  classical
  obtain ⟨Z, hZ, hcomponents⟩ := exists_corona_deletion_with_paid_matching K Δ k hlarge hΔ
  refine ⟨Z, ?_, hcomponents⟩
  have hw := bad_core_cost_le_localLoss_sum K Δ k hlarge hΔ
  change (∑ b ∈ badCores K Δ k, badCoreCost Δ k (K.part b).card (degreeIn G K.C b)) +
    32 * (Δ : ℝ)^6 * selectionGap K k +
    (2 * maximumGoodBlockSize Δ k / minimumAvoidProbability Δ k hlarge) *
      (deficit G Δ k - (∑ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v)) - selectionGap K k) ≥
      (Z.card : ℝ) at hZ
  let L := ∑ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v)
  let R := deficit G Δ k - L - selectionGap K k
  have hL : 0 ≤ L := sum_nonneg (fun v hv => localLoss_nonneg Δ k _ _
    (card_pos.mpr (K.part_nonempty v hv)) (K.local_degree_bound Δ hΔ v hv))
  have hR : 0 ≤ R := by have hb := allocation_budget K Δ k; dsimp [R, L]; linarith
  have hmatch := mul_le_mul_of_nonneg_right (matching_coefficient_le Δ k hlarge) hR
  have hbad := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((Δ : ℝ)^3)] :
    4 * (Δ : ℝ)^6 ≤ 32 * (Δ : ℝ)^6) hL
  change _ ≤ 4 * (Δ : ℝ)^6 * L at hw
  change (2 * maximumGoodBlockSize Δ k / minimumAvoidProbability Δ k hlarge) * R ≤ _ at hmatch
  change _ ≤ _ + 32 * (Δ : ℝ)^6 * selectionGap K k +
    (2 * maximumGoodBlockSize Δ k / minimumAvoidProbability Δ k hlarge) * R at hZ
  dsimp [R] at hmatch hZ
  linarith

theorem exists_corona_deletion_sixth_power (G : SimpleGraph V) (Δ k : ℕ)
    (hno : NoIsolates G) (hΔ : MaxDegreeLE G Δ) (hlarge : 2 * k + 4 ≤ Δ) :
    ∃ Z : Finset V, (Z.card : ℝ) ≤ 32 * (Δ : ℝ)^6 * deficit G Δ k ∧
      ∀ x : {v // v ∉ Z},
        ∃ m a : ℕ, a ∈ optimalParameters Δ k ∧ m + a = Δ + 1 ∧
          Nonempty (corona m a ≃g
            (G.induce {v | v ∉ Z}).induce {y | (G.induce {v | v ∉ Z}).Reachable x y}) := by
  obtain ⟨K⟩ := exists_allocation G hno
  exact allocation_corona_deletion_sixth_power K Δ k hlarge hΔ

theorem near_equality_corona_deletion (G : SimpleGraph V) (Δ k : ℕ)
    (hno : NoIsolates G) (hΔ : MaxDegreeLE G Δ) (hlarge : 2 * k + 4 ≤ Δ)
    (ε : ℝ) (hnear : (constant Δ k - ε) * Fintype.card V ≤ (gammaK G k : ℝ)) :
    ∃ Z : Finset V, (Z.card : ℝ) ≤ 32 * (Δ : ℝ)^6 * ε * Fintype.card V ∧
      ∀ x : {v // v ∉ Z},
        ∃ m a : ℕ, a ∈ optimalParameters Δ k ∧ m + a = Δ + 1 ∧
          Nonempty (corona m a ≃g
            (G.induce {v | v ∉ Z}).induce {y | (G.induce {v | v ∉ Z}).Reachable x y}) := by
  obtain ⟨Z, hZ, hcomponents⟩ := exists_corona_deletion_sixth_power G Δ k hno hΔ hlarge
  refine ⟨Z, hZ.trans ?_, hcomponents⟩
  have hd : deficit G Δ k ≤ ε * Fintype.card V := by unfold deficit; nlinarith [hnear]
  calc
    _ ≤ 32 * (Δ : ℝ)^6 * (ε * Fintype.card V) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by ring

end DirectionA
