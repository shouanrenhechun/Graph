import DirectionA.ExactCoronaStability

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical

set_option maxHeartbeats 80000000
set_option maxRecDepth 20000

theorem constant_table_7_one : constant 7 1 = (5 : ℝ)/9 := by
  obtain ⟨a,ha⟩ := optimalParameters_nonempty 7 1 (by norm_num)
  have hb := optimal_parameter_bounds 7 1 a (by norm_num) ha
  have he := ((mem_optimalParameters 7 1 a).mp ha).2
  have hu : candidate 7 1 a ≤ (5 : ℝ)/9 := by
    have hlow : 2≤a := hb.1
    have hhigh : a≤3 := by omega
    interval_cases a <;> norm_num [DominationTransfer.candidate]
  have hl := candidate_le_constant 7 1 2 (by norm_num)
  norm_num [DominationTransfer.candidate] at hl
  rw [he] at hu
  exact le_antisymm hu hl

theorem optimalParameters_table_7_one : optimalParameters 7 1 = {2} := by
  ext a
  constructor
  · intro ha
    have hb := optimal_parameter_bounds 7 1 a (by norm_num) ha
    have he := ((mem_optimalParameters 7 1 a).mp ha).2
    have hlow : 2≤a := hb.1
    have hhigh : a≤3 := by omega
    interval_cases a <;> norm_num [DominationTransfer.candidate,constant_table_7_one] at *
  · intro ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl
    all_goals norm_num [mem_optimalParameters,DominationTransfer.candidate,constant_table_7_one]

theorem optimalParameter_table_7_one : optimalParameter 7 1=2 := by
  have hm := minimum_optimal_parameter 7 1 (by norm_num)
  rw [optimalParameters_table_7_one] at hm
  simp only [mem_insert,mem_singleton] at hm
  exact hm

theorem goodSizeCap_table_7_one : goodSizeCap 7 1=3 := by
  norm_num [goodSizeCap,optimalParameters_table_7_one]

theorem maximumGoodBlockSize_table_7_one : maximumGoodBlockSize 7 1=18 := by
  norm_num [maximumGoodBlockSize,optimalParameters_table_7_one]

theorem minimumAvoidProbability_table_7_one (hlarge : 2*1+4≤7) :
    minimumAvoidProbability 7 1 hlarge=(2 : ℝ)/5 := by
  have hm := Finset.min'_mem ((optimalParameters 7 1).image (goodPairProbability 7 1))
    ((optimalParameters_nonempty 7 1 hlarge).image _)
  change minimumAvoidProbability 7 1 hlarge ∈ _ at hm
  norm_num [optimalParameters_table_7_one,goodPairProbability,pairAvoidRatio] at hm
  exact hm

private theorem gain_7_2_2_0 : exactPatternGain 7 1 2 2 0=(43 : ℝ)/1575 := by
  have hi : jointPrefixIndices 0 4 4 1={0} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_7_2_2_1 : exactPatternGain 7 1 2 2 1=(1 : ℝ)/35 := by
  have hi : jointPrefixIndices 1 3 3 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_7_2_2_2 : exactPatternGain 7 1 2 2 2=(1 : ℝ)/35 := by
  have hi : jointPrefixIndices 2 2 2 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_7_2_2_3 : exactPatternGain 7 1 2 2 3=(1 : ℝ)/42 := by
  have hi : jointPrefixIndices 3 1 1 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

theorem minimumExactGain_table_7_one (hlarge : 2*1+4≤7) :
    minimumExactGain 7 1 hlarge=(1 : ℝ)/42 := by
  apply le_antisymm
  · have hp : (2,2,3) ∈ exactGainPatterns 7 1 := by
      norm_num [mem_exactGainPatterns,optimalParameters_table_7_one]
    have ht := minimumExactGain_le 7 1 2 2 3 hlarge hp
    simpa only [gain_7_2_2_3] using ht
  · obtain ⟨a,b,c,hp,he⟩ := minimumExactGain_mem 7 1 hlarge
    obtain ⟨ha,hb,hc,hd,hn⟩ := (mem_exactGainPatterns 7 1 a b c).mp hp
    simp only [optimalParameters_table_7_one,mem_insert,mem_singleton] at ha hb
    subst a
    subst b
    all_goals
      have hC : c≤3 := by omega
      interval_cases c <;> first | omega | (norm_num [gain_7_2_2_0,gain_7_2_2_1,gain_7_2_2_2,gain_7_2_2_3] at he; linarith)

theorem optimizedBadCoefficient_table_7_one (hlarge : 2*1+4≤7) :
    optimizedBadCoefficient 7 1 hlarge=(2880 : ℝ) := by
  apply le_antisymm
  · apply Finset.sup'_le
    rintro ⟨a,d⟩ hp
    obtain ⟨ha,hd,hl⟩ := (mem_positiveLocalTypes 7 1 a d).mp hp
    apply (div_le_iff₀ hl).mpr
    have haD : a≤7 := by omega
    interval_cases a
    · have hdD : d≤6 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_7_one,goodDegreeBound,optimalParameter_table_7_one,
          maximumGoodBlockSize_table_7_one,localLoss,selectionProbability,constant_table_7_one] at *
    · have hdD : d≤5 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_7_one,goodDegreeBound,optimalParameter_table_7_one,
          maximumGoodBlockSize_table_7_one,localLoss,selectionProbability,constant_table_7_one] at *
    · have hdD : d≤4 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_7_one,goodDegreeBound,optimalParameter_table_7_one,
          maximumGoodBlockSize_table_7_one,localLoss,selectionProbability,constant_table_7_one] at *
    · have hdD : d≤3 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_7_one,goodDegreeBound,optimalParameter_table_7_one,
          maximumGoodBlockSize_table_7_one,localLoss,selectionProbability,constant_table_7_one] at *
    · have hdD : d≤2 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_7_one,goodDegreeBound,optimalParameter_table_7_one,
          maximumGoodBlockSize_table_7_one,localLoss,selectionProbability,constant_table_7_one] at *
    · have hdD : d≤1 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_7_one,goodDegreeBound,optimalParameter_table_7_one,
          maximumGoodBlockSize_table_7_one,localLoss,selectionProbability,constant_table_7_one] at *
    · have hdD : d≤0 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_7_one,goodDegreeBound,optimalParameter_table_7_one,
          maximumGoodBlockSize_table_7_one,localLoss,selectionProbability,constant_table_7_one] at *

  · have ht := badCoreCost_le_optimized 7 1 3 4 hlarge (by norm_num) (by norm_num)
      (by norm_num [localLoss,selectionProbability,constant_table_7_one])
    norm_num [badCoreCost,goodSizeCap_table_7_one,goodDegreeBound,optimalParameter_table_7_one,
      maximumGoodBlockSize_table_7_one,localLoss,selectionProbability,constant_table_7_one] at ht
    linarith

theorem exactStabilityConstant_table_7_one (hlarge : 2*1+4≤7) :
    exactStabilityConstant 7 1 hlarge=(21420 : ℝ) := by
  norm_num [exactStabilityConstant,optimizedBadCoefficient_table_7_one,exactExchangeCoefficient,
    goodSizeCap_table_7_one,goodDegreeBound,optimalParameter_table_7_one,radiusThreeCost,
    minimumExactGain_table_7_one,maximumGoodBlockSize_table_7_one,minimumAvoidProbability_table_7_one]

theorem constant_table_8_one : constant 8 1 = (7 : ℝ)/12 := by
  obtain ⟨a,ha⟩ := optimalParameters_nonempty 8 1 (by norm_num)
  have hb := optimal_parameter_bounds 8 1 a (by norm_num) ha
  have he := ((mem_optimalParameters 8 1 a).mp ha).2
  have hu : candidate 8 1 a ≤ (7 : ℝ)/12 := by
    have hlow : 2≤a := hb.1
    have hhigh : a≤4 := by omega
    interval_cases a <;> norm_num [DominationTransfer.candidate]
  have hl := candidate_le_constant 8 1 3 (by norm_num)
  norm_num [DominationTransfer.candidate] at hl
  rw [he] at hu
  exact le_antisymm hu hl

theorem optimalParameters_table_8_one : optimalParameters 8 1 = {3} := by
  ext a
  constructor
  · intro ha
    have hb := optimal_parameter_bounds 8 1 a (by norm_num) ha
    have he := ((mem_optimalParameters 8 1 a).mp ha).2
    have hlow : 2≤a := hb.1
    have hhigh : a≤4 := by omega
    interval_cases a <;> norm_num [DominationTransfer.candidate,constant_table_8_one] at *
  · intro ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl
    all_goals norm_num [mem_optimalParameters,DominationTransfer.candidate,constant_table_8_one]

theorem optimalParameter_table_8_one : optimalParameter 8 1=3 := by
  have hm := minimum_optimal_parameter 8 1 (by norm_num)
  rw [optimalParameters_table_8_one] at hm
  simp only [mem_insert,mem_singleton] at hm
  exact hm

theorem goodSizeCap_table_8_one : goodSizeCap 8 1=4 := by
  norm_num [goodSizeCap,optimalParameters_table_8_one]

theorem maximumGoodBlockSize_table_8_one : maximumGoodBlockSize 8 1=24 := by
  norm_num [maximumGoodBlockSize,optimalParameters_table_8_one]

theorem minimumAvoidProbability_table_8_one (hlarge : 2*1+4≤8) :
    minimumAvoidProbability 8 1 hlarge=(2 : ℝ)/5 := by
  have hm := Finset.min'_mem ((optimalParameters 8 1).image (goodPairProbability 8 1))
    ((optimalParameters_nonempty 8 1 hlarge).image _)
  change minimumAvoidProbability 8 1 hlarge ∈ _ at hm
  norm_num [optimalParameters_table_8_one,goodPairProbability,pairAvoidRatio] at hm
  exact hm

private theorem gain_8_3_3_0 : exactPatternGain 8 1 3 3 0=(86 : ℝ)/1575 := by
  have hi : jointPrefixIndices 0 4 4 1={0} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_8_3_3_1 : exactPatternGain 8 1 3 3 1=(2 : ℝ)/35 := by
  have hi : jointPrefixIndices 1 3 3 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_8_3_3_2 : exactPatternGain 8 1 3 3 2=(2 : ℝ)/35 := by
  have hi : jointPrefixIndices 2 2 2 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_8_3_3_3 : exactPatternGain 8 1 3 3 3=(1 : ℝ)/21 := by
  have hi : jointPrefixIndices 3 1 1 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

theorem minimumExactGain_table_8_one (hlarge : 2*1+4≤8) :
    minimumExactGain 8 1 hlarge=(1 : ℝ)/21 := by
  apply le_antisymm
  · have hp : (3,3,3) ∈ exactGainPatterns 8 1 := by
      norm_num [mem_exactGainPatterns,optimalParameters_table_8_one]
    have ht := minimumExactGain_le 8 1 3 3 3 hlarge hp
    simpa only [gain_8_3_3_3] using ht
  · obtain ⟨a,b,c,hp,he⟩ := minimumExactGain_mem 8 1 hlarge
    obtain ⟨ha,hb,hc,hd,hn⟩ := (mem_exactGainPatterns 8 1 a b c).mp hp
    simp only [optimalParameters_table_8_one,mem_insert,mem_singleton] at ha hb
    subst a
    subst b
    all_goals
      have hC : c≤3 := by omega
      interval_cases c <;> first | omega | (norm_num [gain_8_3_3_0,gain_8_3_3_1,gain_8_3_3_2,gain_8_3_3_3] at he; linarith)

theorem optimizedBadCoefficient_table_8_one (hlarge : 2*1+4≤8) :
    optimizedBadCoefficient 8 1 hlarge=(3444 : ℝ) := by
  apply le_antisymm
  · apply Finset.sup'_le
    rintro ⟨a,d⟩ hp
    obtain ⟨ha,hd,hl⟩ := (mem_positiveLocalTypes 8 1 a d).mp hp
    apply (div_le_iff₀ hl).mpr
    have haD : a≤8 := by omega
    interval_cases a
    · have hdD : d≤7 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_8_one,goodDegreeBound,optimalParameter_table_8_one,
          maximumGoodBlockSize_table_8_one,localLoss,selectionProbability,constant_table_8_one] at *
    · have hdD : d≤6 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_8_one,goodDegreeBound,optimalParameter_table_8_one,
          maximumGoodBlockSize_table_8_one,localLoss,selectionProbability,constant_table_8_one] at *
    · have hdD : d≤5 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_8_one,goodDegreeBound,optimalParameter_table_8_one,
          maximumGoodBlockSize_table_8_one,localLoss,selectionProbability,constant_table_8_one] at *
    · have hdD : d≤4 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_8_one,goodDegreeBound,optimalParameter_table_8_one,
          maximumGoodBlockSize_table_8_one,localLoss,selectionProbability,constant_table_8_one] at *
    · have hdD : d≤3 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_8_one,goodDegreeBound,optimalParameter_table_8_one,
          maximumGoodBlockSize_table_8_one,localLoss,selectionProbability,constant_table_8_one] at *
    · have hdD : d≤2 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_8_one,goodDegreeBound,optimalParameter_table_8_one,
          maximumGoodBlockSize_table_8_one,localLoss,selectionProbability,constant_table_8_one] at *
    · have hdD : d≤1 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_8_one,goodDegreeBound,optimalParameter_table_8_one,
          maximumGoodBlockSize_table_8_one,localLoss,selectionProbability,constant_table_8_one] at *
    · have hdD : d≤0 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_8_one,goodDegreeBound,optimalParameter_table_8_one,
          maximumGoodBlockSize_table_8_one,localLoss,selectionProbability,constant_table_8_one] at *

  · have ht := badCoreCost_le_optimized 8 1 2 6 hlarge (by norm_num) (by norm_num)
      (by norm_num [localLoss,selectionProbability,constant_table_8_one])
    norm_num [badCoreCost,goodSizeCap_table_8_one,goodDegreeBound,optimalParameter_table_8_one,
      maximumGoodBlockSize_table_8_one,localLoss,selectionProbability,constant_table_8_one] at ht
    linarith

theorem exactStabilityConstant_table_8_one (hlarge : 2*1+4≤8) :
    exactStabilityConstant 8 1 hlarge=(14280 : ℝ) := by
  norm_num [exactStabilityConstant,optimizedBadCoefficient_table_8_one,exactExchangeCoefficient,
    goodSizeCap_table_8_one,goodDegreeBound,optimalParameter_table_8_one,radiusThreeCost,
    minimumExactGain_table_8_one,maximumGoodBlockSize_table_8_one,minimumAvoidProbability_table_8_one]

theorem constant_table_9_one : constant 9 1 = (17 : ℝ)/28 := by
  obtain ⟨a,ha⟩ := optimalParameters_nonempty 9 1 (by norm_num)
  have hb := optimal_parameter_bounds 9 1 a (by norm_num) ha
  have he := ((mem_optimalParameters 9 1 a).mp ha).2
  have hu : candidate 9 1 a ≤ (17 : ℝ)/28 := by
    have hlow : 2≤a := hb.1
    have hhigh : a≤5 := by omega
    interval_cases a <;> norm_num [DominationTransfer.candidate]
  have hl := candidate_le_constant 9 1 3 (by norm_num)
  norm_num [DominationTransfer.candidate] at hl
  rw [he] at hu
  exact le_antisymm hu hl

theorem optimalParameters_table_9_one : optimalParameters 9 1 = {3} := by
  ext a
  constructor
  · intro ha
    have hb := optimal_parameter_bounds 9 1 a (by norm_num) ha
    have he := ((mem_optimalParameters 9 1 a).mp ha).2
    have hlow : 2≤a := hb.1
    have hhigh : a≤5 := by omega
    interval_cases a <;> norm_num [DominationTransfer.candidate,constant_table_9_one] at *
  · intro ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl
    all_goals norm_num [mem_optimalParameters,DominationTransfer.candidate,constant_table_9_one]

theorem optimalParameter_table_9_one : optimalParameter 9 1=3 := by
  have hm := minimum_optimal_parameter 9 1 (by norm_num)
  rw [optimalParameters_table_9_one] at hm
  simp only [mem_insert,mem_singleton] at hm
  exact hm

theorem goodSizeCap_table_9_one : goodSizeCap 9 1=4 := by
  norm_num [goodSizeCap,optimalParameters_table_9_one]

theorem maximumGoodBlockSize_table_9_one : maximumGoodBlockSize 9 1=28 := by
  norm_num [maximumGoodBlockSize,optimalParameters_table_9_one]

theorem minimumAvoidProbability_table_9_one (hlarge : 2*1+4≤9) :
    minimumAvoidProbability 9 1 hlarge=(10 : ℝ)/21 := by
  have hm := Finset.min'_mem ((optimalParameters 9 1).image (goodPairProbability 9 1))
    ((optimalParameters_nonempty 9 1 hlarge).image _)
  change minimumAvoidProbability 9 1 hlarge ∈ _ at hm
  norm_num [optimalParameters_table_9_one,goodPairProbability,pairAvoidRatio] at hm
  exact hm

private theorem gain_9_3_3_0 : exactPatternGain 9 1 3 3 0=(23 : ℝ)/594 := by
  have hi : jointPrefixIndices 0 5 5 1={0} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_9_3_3_1 : exactPatternGain 9 1 3 3 1=(4 : ℝ)/99 := by
  have hi : jointPrefixIndices 1 4 4 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_9_3_3_2 : exactPatternGain 9 1 3 3 2=(13 : ℝ)/315 := by
  have hi : jointPrefixIndices 2 3 3 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_9_3_3_3 : exactPatternGain 9 1 3 3 3=(5 : ℝ)/126 := by
  have hi : jointPrefixIndices 3 2 2 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_9_3_3_4 : exactPatternGain 9 1 3 3 4=(13 : ℝ)/420 := by
  have hi : jointPrefixIndices 4 1 1 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

theorem minimumExactGain_table_9_one (hlarge : 2*1+4≤9) :
    minimumExactGain 9 1 hlarge=(13 : ℝ)/420 := by
  apply le_antisymm
  · have hp : (3,3,4) ∈ exactGainPatterns 9 1 := by
      norm_num [mem_exactGainPatterns,optimalParameters_table_9_one]
    have ht := minimumExactGain_le 9 1 3 3 4 hlarge hp
    simpa only [gain_9_3_3_4] using ht
  · obtain ⟨a,b,c,hp,he⟩ := minimumExactGain_mem 9 1 hlarge
    obtain ⟨ha,hb,hc,hd,hn⟩ := (mem_exactGainPatterns 9 1 a b c).mp hp
    simp only [optimalParameters_table_9_one,mem_insert,mem_singleton] at ha hb
    subst a
    subst b
    all_goals
      have hC : c≤4 := by omega
      interval_cases c <;> first | omega | (norm_num [gain_9_3_3_0,gain_9_3_3_1,gain_9_3_3_2,gain_9_3_3_3,gain_9_3_3_4] at he; linarith)

theorem optimizedBadCoefficient_table_9_one (hlarge : 2*1+4≤9) :
    optimizedBadCoefficient 9 1 hlarge=(3500 : ℝ) := by
  apply le_antisymm
  · apply Finset.sup'_le
    rintro ⟨a,d⟩ hp
    obtain ⟨ha,hd,hl⟩ := (mem_positiveLocalTypes 9 1 a d).mp hp
    apply (div_le_iff₀ hl).mpr
    have haD : a≤9 := by omega
    interval_cases a
    · have hdD : d≤8 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_9_one,goodDegreeBound,optimalParameter_table_9_one,
          maximumGoodBlockSize_table_9_one,localLoss,selectionProbability,constant_table_9_one] at *
    · have hdD : d≤7 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_9_one,goodDegreeBound,optimalParameter_table_9_one,
          maximumGoodBlockSize_table_9_one,localLoss,selectionProbability,constant_table_9_one] at *
    · have hdD : d≤6 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_9_one,goodDegreeBound,optimalParameter_table_9_one,
          maximumGoodBlockSize_table_9_one,localLoss,selectionProbability,constant_table_9_one] at *
    · have hdD : d≤5 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_9_one,goodDegreeBound,optimalParameter_table_9_one,
          maximumGoodBlockSize_table_9_one,localLoss,selectionProbability,constant_table_9_one] at *
    · have hdD : d≤4 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_9_one,goodDegreeBound,optimalParameter_table_9_one,
          maximumGoodBlockSize_table_9_one,localLoss,selectionProbability,constant_table_9_one] at *
    · have hdD : d≤3 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_9_one,goodDegreeBound,optimalParameter_table_9_one,
          maximumGoodBlockSize_table_9_one,localLoss,selectionProbability,constant_table_9_one] at *
    · have hdD : d≤2 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_9_one,goodDegreeBound,optimalParameter_table_9_one,
          maximumGoodBlockSize_table_9_one,localLoss,selectionProbability,constant_table_9_one] at *
    · have hdD : d≤1 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_9_one,goodDegreeBound,optimalParameter_table_9_one,
          maximumGoodBlockSize_table_9_one,localLoss,selectionProbability,constant_table_9_one] at *
    · have hdD : d≤0 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_9_one,goodDegreeBound,optimalParameter_table_9_one,
          maximumGoodBlockSize_table_9_one,localLoss,selectionProbability,constant_table_9_one] at *

  · have ht := badCoreCost_le_optimized 9 1 4 5 hlarge (by norm_num) (by norm_num)
      (by norm_num [localLoss,selectionProbability,constant_table_9_one])
    norm_num [badCoreCost,goodSizeCap_table_9_one,goodDegreeBound,optimalParameter_table_9_one,
      maximumGoodBlockSize_table_9_one,localLoss,selectionProbability,constant_table_9_one] at ht
    linarith

theorem exactStabilityConstant_table_9_one (hlarge : 2*1+4≤9) :
    exactStabilityConstant 9 1 hlarge=(40320 : ℝ) := by
  norm_num [exactStabilityConstant,optimizedBadCoefficient_table_9_one,exactExchangeCoefficient,
    goodSizeCap_table_9_one,goodDegreeBound,optimalParameter_table_9_one,radiusThreeCost,
    minimumExactGain_table_9_one,maximumGoodBlockSize_table_9_one,minimumAvoidProbability_table_9_one]

theorem constant_table_10_one : constant 10 1 = (22 : ℝ)/35 := by
  obtain ⟨a,ha⟩ := optimalParameters_nonempty 10 1 (by norm_num)
  have hb := optimal_parameter_bounds 10 1 a (by norm_num) ha
  have he := ((mem_optimalParameters 10 1 a).mp ha).2
  have hu : candidate 10 1 a ≤ (22 : ℝ)/35 := by
    have hlow : 2≤a := hb.1
    have hhigh : a≤6 := by omega
    interval_cases a <;> norm_num [DominationTransfer.candidate]
  have hl := candidate_le_constant 10 1 4 (by norm_num)
  norm_num [DominationTransfer.candidate] at hl
  rw [he] at hu
  exact le_antisymm hu hl

theorem optimalParameters_table_10_one : optimalParameters 10 1 = {4} := by
  ext a
  constructor
  · intro ha
    have hb := optimal_parameter_bounds 10 1 a (by norm_num) ha
    have he := ((mem_optimalParameters 10 1 a).mp ha).2
    have hlow : 2≤a := hb.1
    have hhigh : a≤6 := by omega
    interval_cases a <;> norm_num [DominationTransfer.candidate,constant_table_10_one] at *
  · intro ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl
    all_goals norm_num [mem_optimalParameters,DominationTransfer.candidate,constant_table_10_one]

theorem optimalParameter_table_10_one : optimalParameter 10 1=4 := by
  have hm := minimum_optimal_parameter 10 1 (by norm_num)
  rw [optimalParameters_table_10_one] at hm
  simp only [mem_insert,mem_singleton] at hm
  exact hm

theorem goodSizeCap_table_10_one : goodSizeCap 10 1=5 := by
  norm_num [goodSizeCap,optimalParameters_table_10_one]

theorem maximumGoodBlockSize_table_10_one : maximumGoodBlockSize 10 1=35 := by
  norm_num [maximumGoodBlockSize,optimalParameters_table_10_one]

theorem minimumAvoidProbability_table_10_one (hlarge : 2*1+4≤10) :
    minimumAvoidProbability 10 1 hlarge=(10 : ℝ)/21 := by
  have hm := Finset.min'_mem ((optimalParameters 10 1).image (goodPairProbability 10 1))
    ((optimalParameters_nonempty 10 1 hlarge).image _)
  change minimumAvoidProbability 10 1 hlarge ∈ _ at hm
  norm_num [optimalParameters_table_10_one,goodPairProbability,pairAvoidRatio] at hm
  exact hm

private theorem gain_10_4_4_0 : exactPatternGain 10 1 4 4 0=(23 : ℝ)/396 := by
  have hi : jointPrefixIndices 0 5 5 1={0} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_10_4_4_1 : exactPatternGain 10 1 4 4 1=(2 : ℝ)/33 := by
  have hi : jointPrefixIndices 1 4 4 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_10_4_4_2 : exactPatternGain 10 1 4 4 2=(13 : ℝ)/210 := by
  have hi : jointPrefixIndices 2 3 3 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_10_4_4_3 : exactPatternGain 10 1 4 4 3=(5 : ℝ)/84 := by
  have hi : jointPrefixIndices 3 2 2 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_10_4_4_4 : exactPatternGain 10 1 4 4 4=(13 : ℝ)/280 := by
  have hi : jointPrefixIndices 4 1 1 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

theorem minimumExactGain_table_10_one (hlarge : 2*1+4≤10) :
    minimumExactGain 10 1 hlarge=(13 : ℝ)/280 := by
  apply le_antisymm
  · have hp : (4,4,4) ∈ exactGainPatterns 10 1 := by
      norm_num [mem_exactGainPatterns,optimalParameters_table_10_one]
    have ht := minimumExactGain_le 10 1 4 4 4 hlarge hp
    simpa only [gain_10_4_4_4] using ht
  · obtain ⟨a,b,c,hp,he⟩ := minimumExactGain_mem 10 1 hlarge
    obtain ⟨ha,hb,hc,hd,hn⟩ := (mem_exactGainPatterns 10 1 a b c).mp hp
    simp only [optimalParameters_table_10_one,mem_insert,mem_singleton] at ha hb
    subst a
    subst b
    all_goals
      have hC : c≤4 := by omega
      interval_cases c <;> first | omega | (norm_num [gain_10_4_4_0,gain_10_4_4_1,gain_10_4_4_2,gain_10_4_4_3,gain_10_4_4_4] at he; linarith)

theorem optimizedBadCoefficient_table_10_one (hlarge : 2*1+4≤10) :
    optimizedBadCoefficient 10 1 hlarge=(14980 : ℝ) := by
  apply le_antisymm
  · apply Finset.sup'_le
    rintro ⟨a,d⟩ hp
    obtain ⟨ha,hd,hl⟩ := (mem_positiveLocalTypes 10 1 a d).mp hp
    apply (div_le_iff₀ hl).mpr
    have haD : a≤10 := by omega
    interval_cases a
    · have hdD : d≤9 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_10_one,goodDegreeBound,optimalParameter_table_10_one,
          maximumGoodBlockSize_table_10_one,localLoss,selectionProbability,constant_table_10_one] at *
    · have hdD : d≤8 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_10_one,goodDegreeBound,optimalParameter_table_10_one,
          maximumGoodBlockSize_table_10_one,localLoss,selectionProbability,constant_table_10_one] at *
    · have hdD : d≤7 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_10_one,goodDegreeBound,optimalParameter_table_10_one,
          maximumGoodBlockSize_table_10_one,localLoss,selectionProbability,constant_table_10_one] at *
    · have hdD : d≤6 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_10_one,goodDegreeBound,optimalParameter_table_10_one,
          maximumGoodBlockSize_table_10_one,localLoss,selectionProbability,constant_table_10_one] at *
    · have hdD : d≤5 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_10_one,goodDegreeBound,optimalParameter_table_10_one,
          maximumGoodBlockSize_table_10_one,localLoss,selectionProbability,constant_table_10_one] at *
    · have hdD : d≤4 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_10_one,goodDegreeBound,optimalParameter_table_10_one,
          maximumGoodBlockSize_table_10_one,localLoss,selectionProbability,constant_table_10_one] at *
    · have hdD : d≤3 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_10_one,goodDegreeBound,optimalParameter_table_10_one,
          maximumGoodBlockSize_table_10_one,localLoss,selectionProbability,constant_table_10_one] at *
    · have hdD : d≤2 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_10_one,goodDegreeBound,optimalParameter_table_10_one,
          maximumGoodBlockSize_table_10_one,localLoss,selectionProbability,constant_table_10_one] at *
    · have hdD : d≤1 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_10_one,goodDegreeBound,optimalParameter_table_10_one,
          maximumGoodBlockSize_table_10_one,localLoss,selectionProbability,constant_table_10_one] at *
    · have hdD : d≤0 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_10_one,goodDegreeBound,optimalParameter_table_10_one,
          maximumGoodBlockSize_table_10_one,localLoss,selectionProbability,constant_table_10_one] at *

  · have ht := badCoreCost_le_optimized 10 1 3 7 hlarge (by norm_num) (by norm_num)
      (by norm_num [localLoss,selectionProbability,constant_table_10_one])
    norm_num [badCoreCost,goodSizeCap_table_10_one,goodDegreeBound,optimalParameter_table_10_one,
      maximumGoodBlockSize_table_10_one,localLoss,selectionProbability,constant_table_10_one] at ht
    linarith

theorem exactStabilityConstant_table_10_one (hlarge : 2*1+4≤10) :
    exactStabilityConstant 10 1 hlarge=(33600 : ℝ) := by
  norm_num [exactStabilityConstant,optimizedBadCoefficient_table_10_one,exactExchangeCoefficient,
    goodSizeCap_table_10_one,goodDegreeBound,optimalParameter_table_10_one,radiusThreeCost,
    minimumExactGain_table_10_one,maximumGoodBlockSize_table_10_one,minimumAvoidProbability_table_10_one]

theorem constant_table_11_one : constant 11 1 = (13 : ℝ)/20 := by
  obtain ⟨a,ha⟩ := optimalParameters_nonempty 11 1 (by norm_num)
  have hb := optimal_parameter_bounds 11 1 a (by norm_num) ha
  have he := ((mem_optimalParameters 11 1 a).mp ha).2
  have hu : candidate 11 1 a ≤ (13 : ℝ)/20 := by
    have hlow : 2≤a := hb.1
    have hhigh : a≤7 := by omega
    interval_cases a <;> norm_num [DominationTransfer.candidate]
  have hl := candidate_le_constant 11 1 4 (by norm_num)
  norm_num [DominationTransfer.candidate] at hl
  rw [he] at hu
  exact le_antisymm hu hl

theorem optimalParameters_table_11_one : optimalParameters 11 1 = {4} := by
  ext a
  constructor
  · intro ha
    have hb := optimal_parameter_bounds 11 1 a (by norm_num) ha
    have he := ((mem_optimalParameters 11 1 a).mp ha).2
    have hlow : 2≤a := hb.1
    have hhigh : a≤7 := by omega
    interval_cases a <;> norm_num [DominationTransfer.candidate,constant_table_11_one] at *
  · intro ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl
    all_goals norm_num [mem_optimalParameters,DominationTransfer.candidate,constant_table_11_one]

theorem optimalParameter_table_11_one : optimalParameter 11 1=4 := by
  have hm := minimum_optimal_parameter 11 1 (by norm_num)
  rw [optimalParameters_table_11_one] at hm
  simp only [mem_insert,mem_singleton] at hm
  exact hm

theorem goodSizeCap_table_11_one : goodSizeCap 11 1=5 := by
  norm_num [goodSizeCap,optimalParameters_table_11_one]

theorem maximumGoodBlockSize_table_11_one : maximumGoodBlockSize 11 1=40 := by
  norm_num [maximumGoodBlockSize,optimalParameters_table_11_one]

theorem minimumAvoidProbability_table_11_one (hlarge : 2*1+4≤11) :
    minimumAvoidProbability 11 1 hlarge=(15 : ℝ)/28 := by
  have hm := Finset.min'_mem ((optimalParameters 11 1).image (goodPairProbability 11 1))
    ((optimalParameters_nonempty 11 1 hlarge).image _)
  change minimumAvoidProbability 11 1 hlarge ∈ _ at hm
  norm_num [optimalParameters_table_11_one,goodPairProbability,pairAvoidRatio] at hm
  exact hm

private theorem gain_11_4_4_0 : exactPatternGain 11 1 4 4 0=(303 : ℝ)/7007 := by
  have hi : jointPrefixIndices 0 6 6 1={0} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_11_4_4_1 : exactPatternGain 11 1 4 4 1=(45 : ℝ)/1001 := by
  have hi : jointPrefixIndices 1 5 5 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_11_4_4_2 : exactPatternGain 11 1 4 4 2=(32 : ℝ)/693 := by
  have hi : jointPrefixIndices 2 4 4 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_11_4_4_3 : exactPatternGain 11 1 4 4 3=(71 : ℝ)/1540 := by
  have hi : jointPrefixIndices 3 3 3 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_11_4_4_4 : exactPatternGain 11 1 4 4 4=(3 : ℝ)/70 := by
  have hi : jointPrefixIndices 4 2 2 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_11_4_4_5 : exactPatternGain 11 1 4 4 5=(2 : ℝ)/63 := by
  have hi : jointPrefixIndices 5 1 1 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

theorem minimumExactGain_table_11_one (hlarge : 2*1+4≤11) :
    minimumExactGain 11 1 hlarge=(2 : ℝ)/63 := by
  apply le_antisymm
  · have hp : (4,4,5) ∈ exactGainPatterns 11 1 := by
      norm_num [mem_exactGainPatterns,optimalParameters_table_11_one]
    have ht := minimumExactGain_le 11 1 4 4 5 hlarge hp
    simpa only [gain_11_4_4_5] using ht
  · obtain ⟨a,b,c,hp,he⟩ := minimumExactGain_mem 11 1 hlarge
    obtain ⟨ha,hb,hc,hd,hn⟩ := (mem_exactGainPatterns 11 1 a b c).mp hp
    simp only [optimalParameters_table_11_one,mem_insert,mem_singleton] at ha hb
    subst a
    subst b
    all_goals
      have hC : c≤5 := by omega
      interval_cases c <;> first | omega | (norm_num [gain_11_4_4_0,gain_11_4_4_1,gain_11_4_4_2,gain_11_4_4_3,gain_11_4_4_4,gain_11_4_4_5] at he; linarith)

theorem optimizedBadCoefficient_table_11_one (hlarge : 2*1+4≤11) :
    optimizedBadCoefficient 11 1 hlarge=(6390 : ℝ) := by
  apply le_antisymm
  · apply Finset.sup'_le
    rintro ⟨a,d⟩ hp
    obtain ⟨ha,hd,hl⟩ := (mem_positiveLocalTypes 11 1 a d).mp hp
    apply (div_le_iff₀ hl).mpr
    have haD : a≤11 := by omega
    interval_cases a
    · have hdD : d≤10 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_11_one,goodDegreeBound,optimalParameter_table_11_one,
          maximumGoodBlockSize_table_11_one,localLoss,selectionProbability,constant_table_11_one] at *
    · have hdD : d≤9 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_11_one,goodDegreeBound,optimalParameter_table_11_one,
          maximumGoodBlockSize_table_11_one,localLoss,selectionProbability,constant_table_11_one] at *
    · have hdD : d≤8 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_11_one,goodDegreeBound,optimalParameter_table_11_one,
          maximumGoodBlockSize_table_11_one,localLoss,selectionProbability,constant_table_11_one] at *
    · have hdD : d≤7 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_11_one,goodDegreeBound,optimalParameter_table_11_one,
          maximumGoodBlockSize_table_11_one,localLoss,selectionProbability,constant_table_11_one] at *
    · have hdD : d≤6 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_11_one,goodDegreeBound,optimalParameter_table_11_one,
          maximumGoodBlockSize_table_11_one,localLoss,selectionProbability,constant_table_11_one] at *
    · have hdD : d≤5 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_11_one,goodDegreeBound,optimalParameter_table_11_one,
          maximumGoodBlockSize_table_11_one,localLoss,selectionProbability,constant_table_11_one] at *
    · have hdD : d≤4 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_11_one,goodDegreeBound,optimalParameter_table_11_one,
          maximumGoodBlockSize_table_11_one,localLoss,selectionProbability,constant_table_11_one] at *
    · have hdD : d≤3 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_11_one,goodDegreeBound,optimalParameter_table_11_one,
          maximumGoodBlockSize_table_11_one,localLoss,selectionProbability,constant_table_11_one] at *
    · have hdD : d≤2 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_11_one,goodDegreeBound,optimalParameter_table_11_one,
          maximumGoodBlockSize_table_11_one,localLoss,selectionProbability,constant_table_11_one] at *
    · have hdD : d≤1 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_11_one,goodDegreeBound,optimalParameter_table_11_one,
          maximumGoodBlockSize_table_11_one,localLoss,selectionProbability,constant_table_11_one] at *
    · have hdD : d≤0 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_11_one,goodDegreeBound,optimalParameter_table_11_one,
          maximumGoodBlockSize_table_11_one,localLoss,selectionProbability,constant_table_11_one] at *

  · have ht := badCoreCost_le_optimized 11 1 3 8 hlarge (by norm_num) (by norm_num)
      (by norm_num [localLoss,selectionProbability,constant_table_11_one])
    norm_num [badCoreCost,goodSizeCap_table_11_one,goodDegreeBound,optimalParameter_table_11_one,
      maximumGoodBlockSize_table_11_one,localLoss,selectionProbability,constant_table_11_one] at ht
    linarith

theorem exactStabilityConstant_table_11_one (hlarge : 2*1+4≤11) :
    exactStabilityConstant 11 1 hlarge=(81585 : ℝ) := by
  norm_num [exactStabilityConstant,optimizedBadCoefficient_table_11_one,exactExchangeCoefficient,
    goodSizeCap_table_11_one,goodDegreeBound,optimalParameter_table_11_one,radiusThreeCost,
    minimumExactGain_table_11_one,maximumGoodBlockSize_table_11_one,minimumAvoidProbability_table_11_one]

theorem constant_table_12_one : constant 12 1 = (2 : ℝ)/3 := by
  obtain ⟨a,ha⟩ := optimalParameters_nonempty 12 1 (by norm_num)
  have hb := optimal_parameter_bounds 12 1 a (by norm_num) ha
  have he := ((mem_optimalParameters 12 1 a).mp ha).2
  have hu : candidate 12 1 a ≤ (2 : ℝ)/3 := by
    have hlow : 2≤a := hb.1
    have hhigh : a≤8 := by omega
    interval_cases a <;> norm_num [DominationTransfer.candidate]
  have hl := candidate_le_constant 12 1 4 (by norm_num)
  norm_num [DominationTransfer.candidate] at hl
  rw [he] at hu
  exact le_antisymm hu hl

theorem optimalParameters_table_12_one : optimalParameters 12 1 = {4,5} := by
  ext a
  constructor
  · intro ha
    have hb := optimal_parameter_bounds 12 1 a (by norm_num) ha
    have he := ((mem_optimalParameters 12 1 a).mp ha).2
    have hlow : 2≤a := hb.1
    have hhigh : a≤8 := by omega
    interval_cases a <;> norm_num [DominationTransfer.candidate,constant_table_12_one] at *
  · intro ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl | rfl
    all_goals norm_num [mem_optimalParameters,DominationTransfer.candidate,constant_table_12_one]

theorem optimalParameter_table_12_one : optimalParameter 12 1=4 := by
  have hm := minimum_optimal_parameter 12 1 (by norm_num)
  rw [optimalParameters_table_12_one] at hm
  simp only [mem_insert,mem_singleton] at hm
  have ha : 4 ∈ optimalParameters 12 1 := by simp [optimalParameters_table_12_one]
  have hh : optimalParameter 12 1≤4 := by
    rcases (all_optimal_parameters 12 1 4 (by norm_num)).mp ha with h | ⟨h,_⟩ <;> omega
  omega

theorem goodSizeCap_table_12_one : goodSizeCap 12 1=6 := by
  norm_num [goodSizeCap,optimalParameters_table_12_one]

theorem maximumGoodBlockSize_table_12_one : maximumGoodBlockSize 12 1=48 := by
  norm_num [maximumGoodBlockSize,optimalParameters_table_12_one]

theorem minimumAvoidProbability_table_12_one (hlarge : 2*1+4≤12) :
    minimumAvoidProbability 12 1 hlarge=(15 : ℝ)/28 := by
  have hm := Finset.min'_mem ((optimalParameters 12 1).image (goodPairProbability 12 1))
    ((optimalParameters_nonempty 12 1 hlarge).image _)
  change minimumAvoidProbability 12 1 hlarge ∈ _ at hm
  norm_num [optimalParameters_table_12_one,goodPairProbability,pairAvoidRatio] at hm
  apply le_antisymm
  · have ht := minimumAvoidProbability_le 12 1 hlarge (a := 5) (by simp [optimalParameters_table_12_one])
    norm_num [goodPairProbability,pairAvoidRatio] at ht
    exact ht
  · rcases hm with h | h <;> linarith

private theorem gain_12_4_4_0 : exactPatternGain 12 1 4 4 0=(139 : ℝ)/4160 := by
  have hi : jointPrefixIndices 0 7 7 1={0} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_12_4_4_1 : exactPatternGain 12 1 4 4 1=(9 : ℝ)/260 := by
  have hi : jointPrefixIndices 1 6 6 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_12_4_4_2 : exactPatternGain 12 1 4 4 2=(285 : ℝ)/8008 := by
  have hi : jointPrefixIndices 2 5 5 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_12_4_4_3 : exactPatternGain 12 1 4 4 3=(103 : ℝ)/2860 := by
  have hi : jointPrefixIndices 3 4 4 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_12_4_4_4 : exactPatternGain 12 1 4 4 4=(31 : ℝ)/880 := by
  have hi : jointPrefixIndices 4 3 3 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_12_4_4_5 : exactPatternGain 12 1 4 4 5=(7 : ℝ)/220 := by
  have hi : jointPrefixIndices 5 2 2 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_12_4_4_6 : exactPatternGain 12 1 4 4 6=(19 : ℝ)/840 := by
  have hi : jointPrefixIndices 6 1 1 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_12_4_5_0 : exactPatternGain 12 1 4 5 0=(521 : ℝ)/10920 := by
  have hi : jointPrefixIndices 0 7 6 1={0} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_12_4_5_1 : exactPatternGain 12 1 4 5 1=(5591 : ℝ)/112112 := by
  have hi : jointPrefixIndices 1 6 5 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_12_4_5_2 : exactPatternGain 12 1 4 5 2=(415 : ℝ)/8008 := by
  have hi : jointPrefixIndices 2 5 4 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_12_4_5_3 : exactPatternGain 12 1 4 5 3=(1963 : ℝ)/36960 := by
  have hi : jointPrefixIndices 3 4 3 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_12_4_5_4 : exactPatternGain 12 1 4 5 4=(487 : ℝ)/9240 := by
  have hi : jointPrefixIndices 4 3 2 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_12_4_5_5 : exactPatternGain 12 1 4 5 5=(27 : ℝ)/560 := by
  have hi : jointPrefixIndices 5 2 1 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_12_4_5_6 : exactPatternGain 12 1 4 5 6=(17 : ℝ)/504 := by
  have hi : jointPrefixIndices 6 1 0 1={1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_12_5_4_0 : exactPatternGain 12 1 5 4 0=(521 : ℝ)/10920 := by
  have hi : jointPrefixIndices 0 6 7 1={0} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_12_5_4_1 : exactPatternGain 12 1 5 4 1=(5591 : ℝ)/112112 := by
  have hi : jointPrefixIndices 1 5 6 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_12_5_4_2 : exactPatternGain 12 1 5 4 2=(415 : ℝ)/8008 := by
  have hi : jointPrefixIndices 2 4 5 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_12_5_4_3 : exactPatternGain 12 1 5 4 3=(1963 : ℝ)/36960 := by
  have hi : jointPrefixIndices 3 3 4 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_12_5_4_4 : exactPatternGain 12 1 5 4 4=(487 : ℝ)/9240 := by
  have hi : jointPrefixIndices 4 2 3 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_12_5_4_5 : exactPatternGain 12 1 5 4 5=(27 : ℝ)/560 := by
  have hi : jointPrefixIndices 5 1 2 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_12_5_4_6 : exactPatternGain 12 1 5 4 6=(17 : ℝ)/504 := by
  have hi : jointPrefixIndices 6 0 1 1={1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_12_5_5_0 : exactPatternGain 12 1 5 5 0=(404 : ℝ)/7007 := by
  have hi : jointPrefixIndices 0 6 6 1={0} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_12_5_5_1 : exactPatternGain 12 1 5 5 1=(60 : ℝ)/1001 := by
  have hi : jointPrefixIndices 1 5 5 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_12_5_5_2 : exactPatternGain 12 1 5 5 2=(128 : ℝ)/2079 := by
  have hi : jointPrefixIndices 2 4 4 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_12_5_5_3 : exactPatternGain 12 1 5 5 3=(71 : ℝ)/1155 := by
  have hi : jointPrefixIndices 3 3 3 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_12_5_5_4 : exactPatternGain 12 1 5 5 4=(2 : ℝ)/35 := by
  have hi : jointPrefixIndices 4 2 2 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_12_5_5_5 : exactPatternGain 12 1 5 5 5=(8 : ℝ)/189 := by
  have hi : jointPrefixIndices 5 1 1 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

theorem minimumExactGain_table_12_one (hlarge : 2*1+4≤12) :
    minimumExactGain 12 1 hlarge=(19 : ℝ)/840 := by
  apply le_antisymm
  · have hp : (4,4,6) ∈ exactGainPatterns 12 1 := by
      norm_num [mem_exactGainPatterns,optimalParameters_table_12_one]
    have ht := minimumExactGain_le 12 1 4 4 6 hlarge hp
    simpa only [gain_12_4_4_6] using ht
  · obtain ⟨a,b,c,hp,he⟩ := minimumExactGain_mem 12 1 hlarge
    obtain ⟨ha,hb,hc,hd,hn⟩ := (mem_exactGainPatterns 12 1 a b c).mp hp
    simp only [optimalParameters_table_12_one,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    all_goals
      have hC : c≤7 := by omega
      interval_cases c <;> first | omega | (norm_num [gain_12_4_4_0,gain_12_4_4_1,gain_12_4_4_2,gain_12_4_4_3,gain_12_4_4_4,gain_12_4_4_5,gain_12_4_4_6,gain_12_4_5_0,gain_12_4_5_1,gain_12_4_5_2,gain_12_4_5_3,gain_12_4_5_4,gain_12_4_5_5,gain_12_4_5_6,gain_12_5_4_0,gain_12_5_4_1,gain_12_5_4_2,gain_12_5_4_3,gain_12_5_4_4,gain_12_5_4_5,gain_12_5_4_6,gain_12_5_5_0,gain_12_5_5_1,gain_12_5_5_2,gain_12_5_5_3,gain_12_5_5_4,gain_12_5_5_5] at he; linarith)

theorem optimizedBadCoefficient_table_12_one (hlarge : 2*1+4≤12) :
    optimizedBadCoefficient 12 1 hlarge=(6540 : ℝ) := by
  apply le_antisymm
  · apply Finset.sup'_le
    rintro ⟨a,d⟩ hp
    obtain ⟨ha,hd,hl⟩ := (mem_positiveLocalTypes 12 1 a d).mp hp
    apply (div_le_iff₀ hl).mpr
    have haD : a≤12 := by omega
    interval_cases a
    · have hdD : d≤11 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_12_one,goodDegreeBound,optimalParameter_table_12_one,
          maximumGoodBlockSize_table_12_one,localLoss,selectionProbability,constant_table_12_one] at *
    · have hdD : d≤10 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_12_one,goodDegreeBound,optimalParameter_table_12_one,
          maximumGoodBlockSize_table_12_one,localLoss,selectionProbability,constant_table_12_one] at *
    · have hdD : d≤9 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_12_one,goodDegreeBound,optimalParameter_table_12_one,
          maximumGoodBlockSize_table_12_one,localLoss,selectionProbability,constant_table_12_one] at *
    · have hdD : d≤8 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_12_one,goodDegreeBound,optimalParameter_table_12_one,
          maximumGoodBlockSize_table_12_one,localLoss,selectionProbability,constant_table_12_one] at *
    · have hdD : d≤7 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_12_one,goodDegreeBound,optimalParameter_table_12_one,
          maximumGoodBlockSize_table_12_one,localLoss,selectionProbability,constant_table_12_one] at *
    · have hdD : d≤6 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_12_one,goodDegreeBound,optimalParameter_table_12_one,
          maximumGoodBlockSize_table_12_one,localLoss,selectionProbability,constant_table_12_one] at *
    · have hdD : d≤5 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_12_one,goodDegreeBound,optimalParameter_table_12_one,
          maximumGoodBlockSize_table_12_one,localLoss,selectionProbability,constant_table_12_one] at *
    · have hdD : d≤4 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_12_one,goodDegreeBound,optimalParameter_table_12_one,
          maximumGoodBlockSize_table_12_one,localLoss,selectionProbability,constant_table_12_one] at *
    · have hdD : d≤3 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_12_one,goodDegreeBound,optimalParameter_table_12_one,
          maximumGoodBlockSize_table_12_one,localLoss,selectionProbability,constant_table_12_one] at *
    · have hdD : d≤2 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_12_one,goodDegreeBound,optimalParameter_table_12_one,
          maximumGoodBlockSize_table_12_one,localLoss,selectionProbability,constant_table_12_one] at *
    · have hdD : d≤1 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_12_one,goodDegreeBound,optimalParameter_table_12_one,
          maximumGoodBlockSize_table_12_one,localLoss,selectionProbability,constant_table_12_one] at *
    · have hdD : d≤0 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_12_one,goodDegreeBound,optimalParameter_table_12_one,
          maximumGoodBlockSize_table_12_one,localLoss,selectionProbability,constant_table_12_one] at *

  · have ht := badCoreCost_le_optimized 12 1 3 9 hlarge (by norm_num) (by norm_num)
      (by norm_num [localLoss,selectionProbability,constant_table_12_one])
    norm_num [badCoreCost,goodSizeCap_table_12_one,goodDegreeBound,optimalParameter_table_12_one,
      maximumGoodBlockSize_table_12_one,localLoss,selectionProbability,constant_table_12_one] at ht
    linarith

theorem exactStabilityConstant_table_12_one (hlarge : 2*1+4≤12) :
    exactStabilityConstant 12 1 hlarge=(4032000 : ℝ)/19 := by
  norm_num [exactStabilityConstant,optimizedBadCoefficient_table_12_one,exactExchangeCoefficient,
    goodSizeCap_table_12_one,goodDegreeBound,optimalParameter_table_12_one,radiusThreeCost,
    minimumExactGain_table_12_one,maximumGoodBlockSize_table_12_one,minimumAvoidProbability_table_12_one]

theorem constant_table_15_one : constant 15 1 = (5 : ℝ)/7 := by
  obtain ⟨a,ha⟩ := optimalParameters_nonempty 15 1 (by norm_num)
  have hb := optimal_parameter_bounds 15 1 a (by norm_num) ha
  have he := ((mem_optimalParameters 15 1 a).mp ha).2
  have hu : candidate 15 1 a ≤ (5 : ℝ)/7 := by
    have hlow : 2≤a := hb.1
    have hhigh : a≤11 := by omega
    interval_cases a <;> norm_num [DominationTransfer.candidate]
  have hl := candidate_le_constant 15 1 6 (by norm_num)
  norm_num [DominationTransfer.candidate] at hl
  rw [he] at hu
  exact le_antisymm hu hl

theorem optimalParameters_table_15_one : optimalParameters 15 1 = {6} := by
  ext a
  constructor
  · intro ha
    have hb := optimal_parameter_bounds 15 1 a (by norm_num) ha
    have he := ((mem_optimalParameters 15 1 a).mp ha).2
    have hlow : 2≤a := hb.1
    have hhigh : a≤11 := by omega
    interval_cases a <;> norm_num [DominationTransfer.candidate,constant_table_15_one] at *
  · intro ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl
    all_goals norm_num [mem_optimalParameters,DominationTransfer.candidate,constant_table_15_one]

theorem optimalParameter_table_15_one : optimalParameter 15 1=6 := by
  have hm := minimum_optimal_parameter 15 1 (by norm_num)
  rw [optimalParameters_table_15_one] at hm
  simp only [mem_insert,mem_singleton] at hm
  exact hm

theorem goodSizeCap_table_15_one : goodSizeCap 15 1=7 := by
  norm_num [goodSizeCap,optimalParameters_table_15_one]

theorem maximumGoodBlockSize_table_15_one : maximumGoodBlockSize 15 1=70 := by
  norm_num [maximumGoodBlockSize,optimalParameters_table_15_one]

theorem minimumAvoidProbability_table_15_one (hlarge : 2*1+4≤15) :
    minimumAvoidProbability 15 1 hlarge=(28 : ℝ)/45 := by
  have hm := Finset.min'_mem ((optimalParameters 15 1).image (goodPairProbability 15 1))
    ((optimalParameters_nonempty 15 1 hlarge).image _)
  change minimumAvoidProbability 15 1 hlarge ∈ _ at hm
  norm_num [optimalParameters_table_15_one,goodPairProbability,pairAvoidRatio] at hm
  exact hm

private theorem gain_15_6_6_0 : exactPatternGain 15 1 6 6 0=(61 : ℝ)/1377 := by
  have hi : jointPrefixIndices 0 8 8 1={0} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_15_6_6_1 : exactPatternGain 15 1 6 6 1=(7 : ℝ)/153 := by
  have hi : jointPrefixIndices 1 7 7 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_15_6_6_2 : exactPatternGain 15 1 6 6 2=(11 : ℝ)/234 := by
  have hi : jointPrefixIndices 2 6 6 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_15_6_6_3 : exactPatternGain 15 1 6 6 3=(235 : ℝ)/4914 := by
  have hi : jointPrefixIndices 3 5 5 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_15_6_6_4 : exactPatternGain 15 1 6 6 4=(430 : ℝ)/9009 := by
  have hi : jointPrefixIndices 4 4 4 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_15_6_6_5 : exactPatternGain 15 1 6 6 5=(59 : ℝ)/1287 := by
  have hi : jointPrefixIndices 5 3 3 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_15_6_6_6 : exactPatternGain 15 1 6 6 6=(4 : ℝ)/99 := by
  have hi : jointPrefixIndices 6 2 2 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_15_6_6_7 : exactPatternGain 15 1 6 6 7=(1 : ℝ)/36 := by
  have hi : jointPrefixIndices 7 1 1 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

theorem minimumExactGain_table_15_one (hlarge : 2*1+4≤15) :
    minimumExactGain 15 1 hlarge=(1 : ℝ)/36 := by
  apply le_antisymm
  · have hp : (6,6,7) ∈ exactGainPatterns 15 1 := by
      norm_num [mem_exactGainPatterns,optimalParameters_table_15_one]
    have ht := minimumExactGain_le 15 1 6 6 7 hlarge hp
    simpa only [gain_15_6_6_7] using ht
  · obtain ⟨a,b,c,hp,he⟩ := minimumExactGain_mem 15 1 hlarge
    obtain ⟨ha,hb,hc,hd,hn⟩ := (mem_exactGainPatterns 15 1 a b c).mp hp
    simp only [optimalParameters_table_15_one,mem_insert,mem_singleton] at ha hb
    subst a
    subst b
    all_goals
      have hC : c≤7 := by omega
      interval_cases c <;> first | omega | (norm_num [gain_15_6_6_0,gain_15_6_6_1,gain_15_6_6_2,gain_15_6_6_3,gain_15_6_6_4,gain_15_6_6_5,gain_15_6_6_6,gain_15_6_6_7] at he; linarith)

theorem optimizedBadCoefficient_table_15_one (hlarge : 2*1+4≤15) :
    optimizedBadCoefficient 15 1 hlarge=(48972 : ℝ) := by
  apply le_antisymm
  · apply Finset.sup'_le
    rintro ⟨a,d⟩ hp
    obtain ⟨ha,hd,hl⟩ := (mem_positiveLocalTypes 15 1 a d).mp hp
    apply (div_le_iff₀ hl).mpr
    have haD : a≤15 := by omega
    interval_cases a
    · have hdD : d≤14 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_15_one,goodDegreeBound,optimalParameter_table_15_one,
          maximumGoodBlockSize_table_15_one,localLoss,selectionProbability,constant_table_15_one] at *
    · have hdD : d≤13 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_15_one,goodDegreeBound,optimalParameter_table_15_one,
          maximumGoodBlockSize_table_15_one,localLoss,selectionProbability,constant_table_15_one] at *
    · have hdD : d≤12 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_15_one,goodDegreeBound,optimalParameter_table_15_one,
          maximumGoodBlockSize_table_15_one,localLoss,selectionProbability,constant_table_15_one] at *
    · have hdD : d≤11 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_15_one,goodDegreeBound,optimalParameter_table_15_one,
          maximumGoodBlockSize_table_15_one,localLoss,selectionProbability,constant_table_15_one] at *
    · have hdD : d≤10 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_15_one,goodDegreeBound,optimalParameter_table_15_one,
          maximumGoodBlockSize_table_15_one,localLoss,selectionProbability,constant_table_15_one] at *
    · have hdD : d≤9 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_15_one,goodDegreeBound,optimalParameter_table_15_one,
          maximumGoodBlockSize_table_15_one,localLoss,selectionProbability,constant_table_15_one] at *
    · have hdD : d≤8 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_15_one,goodDegreeBound,optimalParameter_table_15_one,
          maximumGoodBlockSize_table_15_one,localLoss,selectionProbability,constant_table_15_one] at *
    · have hdD : d≤7 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_15_one,goodDegreeBound,optimalParameter_table_15_one,
          maximumGoodBlockSize_table_15_one,localLoss,selectionProbability,constant_table_15_one] at *
    · have hdD : d≤6 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_15_one,goodDegreeBound,optimalParameter_table_15_one,
          maximumGoodBlockSize_table_15_one,localLoss,selectionProbability,constant_table_15_one] at *
    · have hdD : d≤5 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_15_one,goodDegreeBound,optimalParameter_table_15_one,
          maximumGoodBlockSize_table_15_one,localLoss,selectionProbability,constant_table_15_one] at *
    · have hdD : d≤4 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_15_one,goodDegreeBound,optimalParameter_table_15_one,
          maximumGoodBlockSize_table_15_one,localLoss,selectionProbability,constant_table_15_one] at *
    · have hdD : d≤3 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_15_one,goodDegreeBound,optimalParameter_table_15_one,
          maximumGoodBlockSize_table_15_one,localLoss,selectionProbability,constant_table_15_one] at *
    · have hdD : d≤2 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_15_one,goodDegreeBound,optimalParameter_table_15_one,
          maximumGoodBlockSize_table_15_one,localLoss,selectionProbability,constant_table_15_one] at *
    · have hdD : d≤1 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_15_one,goodDegreeBound,optimalParameter_table_15_one,
          maximumGoodBlockSize_table_15_one,localLoss,selectionProbability,constant_table_15_one] at *
    · have hdD : d≤0 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_15_one,goodDegreeBound,optimalParameter_table_15_one,
          maximumGoodBlockSize_table_15_one,localLoss,selectionProbability,constant_table_15_one] at *

  · have ht := badCoreCost_le_optimized 15 1 5 10 hlarge (by norm_num) (by norm_num)
      (by norm_num [localLoss,selectionProbability,constant_table_15_one])
    norm_num [badCoreCost,goodSizeCap_table_15_one,goodDegreeBound,optimalParameter_table_15_one,
      maximumGoodBlockSize_table_15_one,localLoss,selectionProbability,constant_table_15_one] at ht
    linarith

theorem exactStabilityConstant_table_15_one (hlarge : 2*1+4≤15) :
    exactStabilityConstant 15 1 hlarge=(294840 : ℝ) := by
  norm_num [exactStabilityConstant,optimizedBadCoefficient_table_15_one,exactExchangeCoefficient,
    goodSizeCap_table_15_one,goodDegreeBound,optimalParameter_table_15_one,radiusThreeCost,
    minimumExactGain_table_15_one,maximumGoodBlockSize_table_15_one,minimumAvoidProbability_table_15_one]

theorem constant_table_20_one : constant 20 1 = (10 : ℝ)/13 := by
  obtain ⟨a,ha⟩ := optimalParameters_nonempty 20 1 (by norm_num)
  have hb := optimal_parameter_bounds 20 1 a (by norm_num) ha
  have he := ((mem_optimalParameters 20 1 a).mp ha).2
  have hu : candidate 20 1 a ≤ (10 : ℝ)/13 := by
    have hlow : 2≤a := hb.1
    have hhigh : a≤16 := by omega
    interval_cases a <;> norm_num [DominationTransfer.candidate]
  have hl := candidate_le_constant 20 1 8 (by norm_num)
  norm_num [DominationTransfer.candidate] at hl
  rw [he] at hu
  exact le_antisymm hu hl

theorem optimalParameters_table_20_one : optimalParameters 20 1 = {8} := by
  ext a
  constructor
  · intro ha
    have hb := optimal_parameter_bounds 20 1 a (by norm_num) ha
    have he := ((mem_optimalParameters 20 1 a).mp ha).2
    have hlow : 2≤a := hb.1
    have hhigh : a≤16 := by omega
    interval_cases a <;> norm_num [DominationTransfer.candidate,constant_table_20_one] at *
  · intro ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl
    all_goals norm_num [mem_optimalParameters,DominationTransfer.candidate,constant_table_20_one]

theorem optimalParameter_table_20_one : optimalParameter 20 1=8 := by
  have hm := minimum_optimal_parameter 20 1 (by norm_num)
  rw [optimalParameters_table_20_one] at hm
  simp only [mem_insert,mem_singleton] at hm
  exact hm

theorem goodSizeCap_table_20_one : goodSizeCap 20 1=9 := by
  norm_num [goodSizeCap,optimalParameters_table_20_one]

theorem maximumGoodBlockSize_table_20_one : maximumGoodBlockSize 20 1=117 := by
  norm_num [maximumGoodBlockSize,optimalParameters_table_20_one]

theorem minimumAvoidProbability_table_20_one (hlarge : 2*1+4≤20) :
    minimumAvoidProbability 20 1 hlarge=(55 : ℝ)/78 := by
  have hm := Finset.min'_mem ((optimalParameters 20 1).image (goodPairProbability 20 1))
    ((optimalParameters_nonempty 20 1 hlarge).image _)
  change minimumAvoidProbability 20 1 hlarge ∈ _ at hm
  norm_num [optimalParameters_table_20_one,goodPairProbability,pairAvoidRatio] at hm
  exact hm

private theorem gain_20_8_8_0 : exactPatternGain 20 1 8 8 0=(13 : ℝ)/368 := by
  have hi : jointPrefixIndices 0 11 11 1={0} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_20_8_8_1 : exactPatternGain 20 1 8 8 1=(5 : ℝ)/138 := by
  have hi : jointPrefixIndices 1 10 10 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_20_8_8_2 : exactPatternGain 20 1 8 8 2=(31 : ℝ)/836 := by
  have hi : jointPrefixIndices 2 9 9 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_20_8_8_3 : exactPatternGain 20 1 8 8 3=(97 : ℝ)/2565 := by
  have hi : jointPrefixIndices 3 8 8 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_20_8_8_4 : exactPatternGain 20 1 8 8 4=(4459 : ℝ)/116280 := by
  have hi : jointPrefixIndices 4 7 7 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_20_8_8_5 : exactPatternGain 20 1 8 8 5=(112 : ℝ)/2907 := by
  have hi : jointPrefixIndices 5 6 6 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_20_8_8_6 : exactPatternGain 20 1 8 8 6=(35 : ℝ)/918 := by
  have hi : jointPrefixIndices 6 5 5 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_20_8_8_7 : exactPatternGain 20 1 8 8 7=(5 : ℝ)/136 := by
  have hi : jointPrefixIndices 7 4 4 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_20_8_8_8 : exactPatternGain 20 1 8 8 8=(211 : ℝ)/6240 := by
  have hi : jointPrefixIndices 8 3 3 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_20_8_8_9 : exactPatternGain 20 1 8 8 9=(11 : ℝ)/390 := by
  have hi : jointPrefixIndices 9 2 2 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_20_8_8_10 : exactPatternGain 20 1 8 8 10=(31 : ℝ)/1716 := by
  have hi : jointPrefixIndices 10 1 1 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

theorem minimumExactGain_table_20_one (hlarge : 2*1+4≤20) :
    minimumExactGain 20 1 hlarge=(31 : ℝ)/1716 := by
  apply le_antisymm
  · have hp : (8,8,10) ∈ exactGainPatterns 20 1 := by
      norm_num [mem_exactGainPatterns,optimalParameters_table_20_one]
    have ht := minimumExactGain_le 20 1 8 8 10 hlarge hp
    simpa only [gain_20_8_8_10] using ht
  · obtain ⟨a,b,c,hp,he⟩ := minimumExactGain_mem 20 1 hlarge
    obtain ⟨ha,hb,hc,hd,hn⟩ := (mem_exactGainPatterns 20 1 a b c).mp hp
    simp only [optimalParameters_table_20_one,mem_insert,mem_singleton] at ha hb
    subst a
    subst b
    all_goals
      have hC : c≤10 := by omega
      interval_cases c <;> first | omega | (norm_num [gain_20_8_8_0,gain_20_8_8_1,gain_20_8_8_2,gain_20_8_8_3,gain_20_8_8_4,gain_20_8_8_5,gain_20_8_8_6,gain_20_8_8_7,gain_20_8_8_8,gain_20_8_8_9,gain_20_8_8_10] at he; linarith)

theorem optimizedBadCoefficient_table_20_one (hlarge : 2*1+4≤20) :
    optimizedBadCoefficient 20 1 hlarge=(128492 : ℝ) := by
  apply le_antisymm
  · apply Finset.sup'_le
    rintro ⟨a,d⟩ hp
    obtain ⟨ha,hd,hl⟩ := (mem_positiveLocalTypes 20 1 a d).mp hp
    apply (div_le_iff₀ hl).mpr
    have haD : a≤20 := by omega
    interval_cases a
    · have hdD : d≤19 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_20_one,goodDegreeBound,optimalParameter_table_20_one,
          maximumGoodBlockSize_table_20_one,localLoss,selectionProbability,constant_table_20_one] at *
    · have hdD : d≤18 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_20_one,goodDegreeBound,optimalParameter_table_20_one,
          maximumGoodBlockSize_table_20_one,localLoss,selectionProbability,constant_table_20_one] at *
    · have hdD : d≤17 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_20_one,goodDegreeBound,optimalParameter_table_20_one,
          maximumGoodBlockSize_table_20_one,localLoss,selectionProbability,constant_table_20_one] at *
    · have hdD : d≤16 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_20_one,goodDegreeBound,optimalParameter_table_20_one,
          maximumGoodBlockSize_table_20_one,localLoss,selectionProbability,constant_table_20_one] at *
    · have hdD : d≤15 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_20_one,goodDegreeBound,optimalParameter_table_20_one,
          maximumGoodBlockSize_table_20_one,localLoss,selectionProbability,constant_table_20_one] at *
    · have hdD : d≤14 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_20_one,goodDegreeBound,optimalParameter_table_20_one,
          maximumGoodBlockSize_table_20_one,localLoss,selectionProbability,constant_table_20_one] at *
    · have hdD : d≤13 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_20_one,goodDegreeBound,optimalParameter_table_20_one,
          maximumGoodBlockSize_table_20_one,localLoss,selectionProbability,constant_table_20_one] at *
    · have hdD : d≤12 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_20_one,goodDegreeBound,optimalParameter_table_20_one,
          maximumGoodBlockSize_table_20_one,localLoss,selectionProbability,constant_table_20_one] at *
    · have hdD : d≤11 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_20_one,goodDegreeBound,optimalParameter_table_20_one,
          maximumGoodBlockSize_table_20_one,localLoss,selectionProbability,constant_table_20_one] at *
    · have hdD : d≤10 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_20_one,goodDegreeBound,optimalParameter_table_20_one,
          maximumGoodBlockSize_table_20_one,localLoss,selectionProbability,constant_table_20_one] at *
    · have hdD : d≤9 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_20_one,goodDegreeBound,optimalParameter_table_20_one,
          maximumGoodBlockSize_table_20_one,localLoss,selectionProbability,constant_table_20_one] at *
    · have hdD : d≤8 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_20_one,goodDegreeBound,optimalParameter_table_20_one,
          maximumGoodBlockSize_table_20_one,localLoss,selectionProbability,constant_table_20_one] at *
    · have hdD : d≤7 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_20_one,goodDegreeBound,optimalParameter_table_20_one,
          maximumGoodBlockSize_table_20_one,localLoss,selectionProbability,constant_table_20_one] at *
    · have hdD : d≤6 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_20_one,goodDegreeBound,optimalParameter_table_20_one,
          maximumGoodBlockSize_table_20_one,localLoss,selectionProbability,constant_table_20_one] at *
    · have hdD : d≤5 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_20_one,goodDegreeBound,optimalParameter_table_20_one,
          maximumGoodBlockSize_table_20_one,localLoss,selectionProbability,constant_table_20_one] at *
    · have hdD : d≤4 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_20_one,goodDegreeBound,optimalParameter_table_20_one,
          maximumGoodBlockSize_table_20_one,localLoss,selectionProbability,constant_table_20_one] at *
    · have hdD : d≤3 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_20_one,goodDegreeBound,optimalParameter_table_20_one,
          maximumGoodBlockSize_table_20_one,localLoss,selectionProbability,constant_table_20_one] at *
    · have hdD : d≤2 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_20_one,goodDegreeBound,optimalParameter_table_20_one,
          maximumGoodBlockSize_table_20_one,localLoss,selectionProbability,constant_table_20_one] at *
    · have hdD : d≤1 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_20_one,goodDegreeBound,optimalParameter_table_20_one,
          maximumGoodBlockSize_table_20_one,localLoss,selectionProbability,constant_table_20_one] at *
    · have hdD : d≤0 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_20_one,goodDegreeBound,optimalParameter_table_20_one,
          maximumGoodBlockSize_table_20_one,localLoss,selectionProbability,constant_table_20_one] at *

  · have ht := badCoreCost_le_optimized 20 1 7 13 hlarge (by norm_num) (by norm_num)
      (by norm_num [localLoss,selectionProbability,constant_table_20_one])
    norm_num [badCoreCost,goodSizeCap_table_20_one,goodDegreeBound,optimalParameter_table_20_one,
      maximumGoodBlockSize_table_20_one,localLoss,selectionProbability,constant_table_20_one] at ht
    linarith

theorem exactStabilityConstant_table_20_one (hlarge : 2*1+4≤20) :
    exactStabilityConstant 20 1 hlarge=(45220032 : ℝ)/31 := by
  norm_num [exactStabilityConstant,optimizedBadCoefficient_table_20_one,exactExchangeCoefficient,
    goodSizeCap_table_20_one,goodDegreeBound,optimalParameter_table_20_one,radiusThreeCost,
    minimumExactGain_table_20_one,maximumGoodBlockSize_table_20_one,minimumAvoidProbability_table_20_one]

theorem constant_table_30_one : constant 30 1 = (206 : ℝ)/247 := by
  obtain ⟨a,ha⟩ := optimalParameters_nonempty 30 1 (by norm_num)
  have hb := optimal_parameter_bounds 30 1 a (by norm_num) ha
  have he := ((mem_optimalParameters 30 1 a).mp ha).2
  have hu : candidate 30 1 a ≤ (206 : ℝ)/247 := by
    have hlow : 2≤a := hb.1
    have hhigh : a≤26 := by omega
    interval_cases a <;> norm_num [DominationTransfer.candidate]
  have hl := candidate_le_constant 30 1 12 (by norm_num)
  norm_num [DominationTransfer.candidate] at hl
  rw [he] at hu
  exact le_antisymm hu hl

theorem optimalParameters_table_30_one : optimalParameters 30 1 = {12} := by
  ext a
  constructor
  · intro ha
    have hb := optimal_parameter_bounds 30 1 a (by norm_num) ha
    have he := ((mem_optimalParameters 30 1 a).mp ha).2
    have hlow : 2≤a := hb.1
    have hhigh : a≤26 := by omega
    interval_cases a <;> norm_num [DominationTransfer.candidate,constant_table_30_one] at *
  · intro ha
    simp only [mem_insert,mem_singleton] at ha
    rcases ha with rfl
    all_goals norm_num [mem_optimalParameters,DominationTransfer.candidate,constant_table_30_one]

theorem optimalParameter_table_30_one : optimalParameter 30 1=12 := by
  have hm := minimum_optimal_parameter 30 1 (by norm_num)
  rw [optimalParameters_table_30_one] at hm
  simp only [mem_insert,mem_singleton] at hm
  exact hm

theorem goodSizeCap_table_30_one : goodSizeCap 30 1=13 := by
  norm_num [goodSizeCap,optimalParameters_table_30_one]

theorem maximumGoodBlockSize_table_30_one : maximumGoodBlockSize 30 1=247 := by
  norm_num [maximumGoodBlockSize,optimalParameters_table_30_one]

theorem minimumAvoidProbability_table_30_one (hlarge : 2*1+4≤30) :
    minimumAvoidProbability 30 1 hlarge=(136 : ℝ)/171 := by
  have hm := Finset.min'_mem ((optimalParameters 30 1).image (goodPairProbability 30 1))
    ((optimalParameters_nonempty 30 1 hlarge).image _)
  change minimumAvoidProbability 30 1 hlarge ∈ _ at hm
  norm_num [optimalParameters_table_30_one,goodPairProbability,pairAvoidRatio] at hm
  exact hm

private theorem gain_30_12_12_0 : exactPatternGain 30 1 12 12 0=(283 : ℝ)/11340 := by
  have hi : jointPrefixIndices 0 17 17 1={0} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_30_12_12_1 : exactPatternGain 30 1 12 12 1=(8 : ℝ)/315 := by
  have hi : jointPrefixIndices 1 16 16 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_30_12_12_2 : exactPatternGain 30 1 12 12 2=(245 : ℝ)/9486 := by
  have hi : jointPrefixIndices 2 15 15 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_30_12_12_3 : exactPatternGain 30 1 12 12 3=(1757 : ℝ)/66960 := by
  have hi : jointPrefixIndices 3 14 14 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_30_12_12_4 : exactPatternGain 30 1 12 12 4=(34463 : ℝ)/1294560 := by
  have hi : jointPrefixIndices 4 13 13 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_30_12_12_5 : exactPatternGain 30 1 12 12 5=(7634 : ℝ)/283185 := by
  have hi : jointPrefixIndices 5 12 12 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_30_12_12_6 : exactPatternGain 30 1 12 12 6=(4477 : ℝ)/164430 := by
  have hi : jointPrefixIndices 6 11 11 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_30_12_12_7 : exactPatternGain 30 1 12 12 7=(3905 : ℝ)/142506 := by
  have hi : jointPrefixIndices 7 10 10 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_30_12_12_8 : exactPatternGain 30 1 12 12 8=(6743 : ℝ)/245700 := by
  have hi : jointPrefixIndices 8 9 9 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_30_12_12_9 : exactPatternGain 30 1 12 12 9=(2156 : ℝ)/78975 := by
  have hi : jointPrefixIndices 9 8 8 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_30_12_12_10 : exactPatternGain 30 1 12 12 10=(3619 : ℝ)/134550 := by
  have hi : jointPrefixIndices 10 7 7 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_30_12_12_11 : exactPatternGain 30 1 12 12 11=(541 : ℝ)/20700 := by
  have hi : jointPrefixIndices 11 6 6 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_30_12_12_12 : exactPatternGain 30 1 12 12 12=(865 : ℝ)/34776 := by
  have hi : jointPrefixIndices 12 5 5 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_30_12_12_13 : exactPatternGain 30 1 12 12 13=(166 : ℝ)/7245 := by
  have hi : jointPrefixIndices 13 4 4 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_30_12_12_14 : exactPatternGain 30 1 12 12 14=(239 : ℝ)/11970 := by
  have hi : jointPrefixIndices 14 3 3 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_30_12_12_15 : exactPatternGain 30 1 12 12 15=(187 : ℝ)/11970 := by
  have hi : jointPrefixIndices 15 2 2 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

private theorem gain_30_12_12_16 : exactPatternGain 30 1 12 12 16=(539 : ℝ)/58140 := by
  have hi : jointPrefixIndices 16 1 1 1={0,1} := by
    ext i
    simp only [mem_jointPrefixIndices,mem_insert,mem_singleton]
    omega
  norm_num [exactPatternGain,jointPatternGain,jointPatternProbability,hi,Nat.choose_succ_succ]

theorem minimumExactGain_table_30_one (hlarge : 2*1+4≤30) :
    minimumExactGain 30 1 hlarge=(539 : ℝ)/58140 := by
  apply le_antisymm
  · have hp : (12,12,16) ∈ exactGainPatterns 30 1 := by
      norm_num [mem_exactGainPatterns,optimalParameters_table_30_one]
    have ht := minimumExactGain_le 30 1 12 12 16 hlarge hp
    simpa only [gain_30_12_12_16] using ht
  · obtain ⟨a,b,c,hp,he⟩ := minimumExactGain_mem 30 1 hlarge
    obtain ⟨ha,hb,hc,hd,hn⟩ := (mem_exactGainPatterns 30 1 a b c).mp hp
    simp only [optimalParameters_table_30_one,mem_insert,mem_singleton] at ha hb
    subst a
    subst b
    all_goals
      have hC : c≤16 := by omega
      interval_cases c <;> first | omega | (norm_num [gain_30_12_12_0,gain_30_12_12_1,gain_30_12_12_2,gain_30_12_12_3,gain_30_12_12_4,gain_30_12_12_5,gain_30_12_12_6,gain_30_12_12_7,gain_30_12_12_8,gain_30_12_12_9,gain_30_12_12_10,gain_30_12_12_11,gain_30_12_12_12,gain_30_12_12_13,gain_30_12_12_14,gain_30_12_12_15,gain_30_12_12_16] at he; linarith)

theorem optimizedBadCoefficient_table_30_one (hlarge : 2*1+4≤30) :
    optimizedBadCoefficient 30 1 hlarge=(550563 : ℝ) := by
  apply le_antisymm
  · apply Finset.sup'_le
    rintro ⟨a,d⟩ hp
    obtain ⟨ha,hd,hl⟩ := (mem_positiveLocalTypes 30 1 a d).mp hp
    apply (div_le_iff₀ hl).mpr
    have haD : a≤30 := by omega
    interval_cases a
    · have hdD : d≤29 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤28 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤27 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤26 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤25 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤24 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤23 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤22 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤21 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤20 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤19 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤18 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤17 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤16 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤15 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤14 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤13 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤12 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤11 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤10 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤9 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤8 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤7 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤6 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤5 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤4 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤3 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤2 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤1 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *
    · have hdD : d≤0 := by omega
      interval_cases d <;>
        norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
          maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at *

  · have ht := badCoreCost_le_optimized 30 1 11 19 hlarge (by norm_num) (by norm_num)
      (by norm_num [localLoss,selectionProbability,constant_table_30_one])
    norm_num [badCoreCost,goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,
      maximumGoodBlockSize_table_30_one,localLoss,selectionProbability,constant_table_30_one] at ht
    linarith

theorem exactStabilityConstant_table_30_one (hlarge : 2*1+4≤30) :
    exactStabilityConstant 30 1 hlarge=(7890760800 : ℝ)/539 := by
  norm_num [exactStabilityConstant,optimizedBadCoefficient_table_30_one,exactExchangeCoefficient,
    goodSizeCap_table_30_one,goodDegreeBound,optimalParameter_table_30_one,radiusThreeCost,
    minimumExactGain_table_30_one,maximumGoodBlockSize_table_30_one,minimumAvoidProbability_table_30_one]

end DirectionA
