import DirectionA.OptimizedStability

namespace DirectionA
open Finset ForestBipartite DominationTransfer

theorem optimalParameter_six_one : optimalParameter 6 1 = 2 := by
  have hh := optimal_parameter_bounds 6 1 _ (by norm_num) (minimum_optimal_parameter 6 1 (by norm_num))
  omega

theorem constant_six_one : constant 6 1 = (8 : ℝ) / 15 := by
  rw [constant_closed_form 6 1 (by norm_num), optimalParameter_six_one]
  norm_num [DominationTransfer.candidate]

theorem optimalParameters_six_one : optimalParameters 6 1 = {2} := by
  classical
  ext a
  constructor
  · intro ha
    obtain ⟨hI, he⟩ := (mem_optimalParameters 6 1 a).mp ha
    have hb := mem_Icc.mp hI
    norm_num at hb
    have ha4 : a ≤ 4 := by omega
    have ha1 : 1 ≤ a := hb.1
    interval_cases a <;> norm_num [DominationTransfer.candidate, constant_six_one] at *
  · intro ha
    have he : a = 2 := mem_singleton.mp ha
    subst a
    norm_num [mem_optimalParameters, DominationTransfer.candidate, constant_six_one]

theorem goodSizeCap_six_one : goodSizeCap 6 1 = 3 := by
  simp [goodSizeCap, optimalParameters_six_one]

theorem maximumGoodBlockSize_six_one : maximumGoodBlockSize 6 1 = 15 := by
  norm_num [maximumGoodBlockSize, optimalParameters_six_one]

theorem minimumAvoidProbability_six_one (hlarge : 2 * 1 + 4 ≤ 6) :
    minimumAvoidProbability 6 1 hlarge = (3 : ℝ) / 10 := by
  have hm := Finset.min'_mem ((optimalParameters 6 1).image (goodPairProbability 6 1))
    ((optimalParameters_nonempty 6 1 hlarge).image _)
  change minimumAvoidProbability 6 1 hlarge ∈ _ at hm
  norm_num [optimalParameters_six_one, goodPairProbability, pairAvoidRatio] at hm
  exact hm

theorem goodExchangeCoefficient_six_one : goodExchangeCoefficient 6 1 = 28800 := by
  norm_num [goodExchangeCoefficient, goodSizeCap_six_one, goodDegreeBound, goodWeightFloor,
    optimalParameter_six_one, radiusThreeCost, uniformSwitchCoefficient]

theorem optimizedBadCoefficient_six_one (hlarge : 2 * 1 + 4 ≤ 6) :
    optimizedBadCoefficient 6 1 hlarge = 1155 := by
  classical
  apply le_antisymm
  · apply Finset.sup'_le
    rintro ⟨a, d⟩ hp
    obtain ⟨ha, hd, hl⟩ := (mem_positiveLocalTypes 6 1 a d).mp hp
    apply (div_le_iff₀ hl).mpr
    have ha6 : a ≤ 6 := by omega
    have hd5 : d ≤ 5 := by omega
    interval_cases a <;> interval_cases d <;>
      norm_num [badCoreCost, goodSizeCap_six_one, goodDegreeBound, optimalParameter_six_one,
        maximumGoodBlockSize_six_one, localLoss, selectionProbability, constant_six_one] at *
  · have hb := badCoreCost_le_optimized 6 1 1 0 hlarge (by norm_num) (by norm_num)
      (by norm_num [localLoss, constant_six_one])
    norm_num [badCoreCost, goodSizeCap_six_one, goodDegreeBound, optimalParameter_six_one,
      maximumGoodBlockSize_six_one, localLoss, constant_six_one] at hb
    linarith

/-- A concrete proved improvement of the uniform bound. This uses lambda_0,
not the sharper exact-pattern constant 43200/7 in the paper. -/
theorem polynomialStabilityConstant_six_one (hlarge : 2 * 1 + 4 ≤ 6) :
    polynomialStabilityConstant 6 1 hlarge = 28800 := by
  norm_num [polynomialStabilityConstant, optimizedBadCoefficient_six_one,
    goodExchangeCoefficient_six_one, maximumGoodBlockSize_six_one, minimumAvoidProbability_six_one]

end DirectionA
