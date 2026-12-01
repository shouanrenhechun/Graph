import DirectionA.ExactPatternGraph
import DirectionA.StabilityExampleSix

namespace DirectionA
open Finset ForestBipartite DominationTransfer

noncomputable def exactExchangeCoefficient (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) : ℝ :=
  (goodSizeCap Δ k : ℝ) * radiusThreeCost (goodDegreeBound Δ k) / minimumExactGain Δ k hlarge

noncomputable def exactStabilityConstant (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) : ℝ :=
  max (optimizedBadCoefficient Δ k hlarge)
    (max (exactExchangeCoefficient Δ k hlarge)
      (2 * maximumGoodBlockSize Δ k / minimumAvoidProbability Δ k hlarge))

theorem exactExchangeCoefficient_nonneg (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) :
    0 ≤ exactExchangeCoefficient Δ k hlarge := by
  have hd := good_uniform_parameter_bounds Δ k hlarge
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (radiusThreeCost_nonneg _ (by omega)))
    (minimumExactGain_pos Δ k hlarge).le

theorem exactExchangeCoefficient_le_polynomial (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) :
    exactExchangeCoefficient Δ k hlarge ≤ goodExchangeCoefficient Δ k := by
  have hd := good_uniform_parameter_bounds Δ k hlarge
  exact div_le_div_of_nonneg_left
    (mul_nonneg (Nat.cast_nonneg _) (radiusThreeCost_nonneg _ (by omega)))
    (uniformSwitchCoefficient_pos _ _ hd.1 hd.2.2.1) (minimumExactGain_lower Δ k hlarge)

theorem exactStabilityConstant_nonneg (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) :
    0 ≤ exactStabilityConstant Δ k hlarge :=
  (optimizedBadCoefficient_nonneg Δ k hlarge).trans (le_max_left _ _)

theorem exactStabilityConstant_le_polynomial (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) :
    exactStabilityConstant Δ k hlarge ≤ polynomialStabilityConstant Δ k hlarge := by
  exact max_le_max le_rfl (max_le_max (exactExchangeCoefficient_le_polynomial Δ k hlarge) le_rfl)

theorem exactStabilityConstant_le (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) :
    exactStabilityConstant Δ k hlarge ≤ 32 * (Δ : ℝ)^6 :=
  (exactStabilityConstant_le_polynomial Δ k hlarge).trans (polynomialStabilityConstant_le Δ k hlarge)

theorem exactPatternGain_six_zero : exactPatternGain 6 1 2 2 0 = (23 : ℝ) / 560 := by
  norm_num [exactPatternGain, jointPatternGain, jointPatternProbability_six_zero]

theorem exactPatternGain_six_one : exactPatternGain 6 1 2 2 1 = (3 : ℝ) / 70 := by
  norm_num [exactPatternGain, jointPatternGain, jointPatternProbability_six_one]

theorem exactPatternGain_six_two : exactPatternGain 6 1 2 2 2 = (7 : ℝ) / 180 := by
  norm_num [exactPatternGain, jointPatternGain, jointPatternProbability_six_two]

theorem minimumExactGain_six_one (hlarge : 2 * 1 + 4 ≤ 6) : minimumExactGain 6 1 hlarge = (7 : ℝ) / 180 := by
  classical
  apply le_antisymm
  · have hp : (2, 2, 2) ∈ exactGainPatterns 6 1 := by
      norm_num [mem_exactGainPatterns, optimalParameters_six_one]
    have hm := minimumExactGain_le 6 1 2 2 2 hlarge hp
    simpa only [exactPatternGain_six_two] using hm
  · obtain ⟨a, b, c, hp, he⟩ := minimumExactGain_mem 6 1 hlarge
    obtain ⟨ha, hb, hc, hd, hn⟩ := (mem_exactGainPatterns 6 1 a b c).mp hp
    have ha2 : a = 2 := by simpa only [optimalParameters_six_one, mem_singleton] using ha
    have hb2 : b = 2 := by simpa only [optimalParameters_six_one, mem_singleton] using hb
    subst a
    subst b
    have hc2 : c ≤ 2 := by norm_num at hn; omega
    interval_cases c <;>
      norm_num [exactPatternGain_six_zero, exactPatternGain_six_one, exactPatternGain_six_two] at he <;> linarith

theorem exactExchangeCoefficient_six_one (hlarge : 2 * 1 + 4 ≤ 6) :
    exactExchangeCoefficient 6 1 hlarge = (43200 : ℝ) / 7 := by
  norm_num [exactExchangeCoefficient, goodSizeCap_six_one, goodDegreeBound, optimalParameter_six_one,
    radiusThreeCost, minimumExactGain_six_one]

/-- This identifies the paper's scalar constant. The separate global
deletion proof must still charge exchange blocks using minimumExactGain. -/
theorem exactStabilityConstant_six_one (hlarge : 2 * 1 + 4 ≤ 6) :
    exactStabilityConstant 6 1 hlarge = (43200 : ℝ) / 7 := by
  norm_num [exactStabilityConstant, optimizedBadCoefficient_six_one,
    exactExchangeCoefficient_six_one, maximumGoodBlockSize_six_one, minimumAvoidProbability_six_one]

end DirectionA
