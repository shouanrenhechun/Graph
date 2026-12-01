import DirectionA.JointPrefixIntegral
import DirectionA.SwitchCoordinate

namespace DirectionA
open Finset ForestBipartite DominationTransfer MeasureTheory
open scoped BigOperators Interval
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def thresholdIndicator (A : Finset V) (k : ℕ) (S : Finset V) : ℝ := by
  classical exact if (S ∩ A).card = k then 1 else 0

theorem thresholdDifference_abs_exact (A B S : Finset V) (k : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |thresholdDifference A B k a b S| = a * thresholdIndicator A k S + b * thresholdIndicator B k S -
      2 * min a b * jointThresholdIndicator A B k S := by
  classical
  by_cases hA : (S ∩ A).card = k <;> by_cases hB : (S ∩ B).card = k
  · by_cases hab : a ≤ b
    · simp only [thresholdDifference, thresholdIndicator, jointThresholdIndicator, hA, hB,
        and_self, ite_true, mul_one, min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab)]
      ring
    · have hba : b ≤ a := le_of_not_ge hab
      simp only [thresholdDifference, thresholdIndicator, jointThresholdIndicator, hA, hB,
        and_self, ite_true, mul_one, min_eq_right hba, abs_of_nonneg (sub_nonneg.mpr hba)]
      ring
  · simp [thresholdDifference, thresholdIndicator, jointThresholdIndicator, hA, hB, abs_of_nonneg ha]
  · simp [thresholdDifference, thresholdIndicator, jointThresholdIndicator, hA, hB, abs_of_nonneg hb]
  · simp [thresholdDifference, thresholdIndicator, jointThresholdIndicator, hA, hB]

theorem thresholdIndicator_integral (T A : Finset V) (hA : A ⊆ T) (k : ℕ) (hk : k ≤ A.card) :
    (∫ t : ℝ in 0..1, prefixMixture (thresholdIndicator A k) T t) = 1 / ((A.card : ℝ) + 1) := by
  classical
  have hf : prefixMixture (thresholdIndicator A k) T = bernsteinMass A.card k := by
    funext t
    exact prefixMixture_inter_card_event T A hA k t
  rw [hf, bernsteinMass_integral _ _ hk]

/-- Exact absolute two-threshold integral, using the genuine prefix measure.
The nonnegative weight hypotheses are required for the min-weight identity. -/
theorem threshold_integral_exact (A B : Finset V) (k : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hkA : k ≤ A.card) (hkB : k ≤ B.card) :
    (∫ t : ℝ in 0..1, prefixMixture (fun S => |thresholdDifference A B k a b S|) (A ∪ B) t) =
      a / ((A.card : ℝ) + 1) + b / ((B.card : ℝ) + 1) -
        2 * min a b * jointPatternProbability (A ∩ B).card (A \ B).card (B \ A).card k := by
  classical
  let T := A ∪ B
  have hs : (∑ S ∈ T.powerset, betaMoment S.card (T.card - S.card) * |thresholdDifference A B k a b S|) =
      a * (∑ S ∈ T.powerset, betaMoment S.card (T.card - S.card) * thresholdIndicator A k S) +
      b * (∑ S ∈ T.powerset, betaMoment S.card (T.card - S.card) * thresholdIndicator B k S) -
      (2 * min a b) * (∑ S ∈ T.powerset, betaMoment S.card (T.card - S.card) * jointThresholdIndicator A B k S) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro S _
    rw [thresholdDifference_abs_exact A B S k a b ha hb]
    ring
  rw [prefixMixture_integral]
  change (∑ S ∈ T.powerset, _) = _
  rw [hs, ← prefixMixture_integral, ← prefixMixture_integral, ← prefixMixture_integral]
  rw [thresholdIndicator_integral T A subset_union_left k hkA,
    thresholdIndicator_integral T B subset_union_right k hkB]
  change a * _ + b * _ - (2 * min a b) * jointPrefixIntegral A B k = _
  rw [jointPrefixIntegral_formula]
  ring

theorem thresholdDifference_inter_union (A B S : Finset V) (k : ℕ) (a b : ℝ) :
    thresholdDifference A B k a b (S ∩ (A ∪ B)) = thresholdDifference A B k a b S := by
  simp only [thresholdDifference, inter_assoc,
    inter_eq_right.mpr (subset_union_left : A ⊆ A ∪ B),
    inter_eq_right.mpr (subset_union_right : B ⊆ A ∪ B)]

/-- Extra prefix coordinates do not affect either threshold and sum out.
This permits direct use on the actual graph's local prefix remainder. -/
theorem threshold_integral_exact_over (T A B : Finset V) (hAT : A ⊆ T) (hBT : B ⊆ T)
    (k : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hkA : k ≤ A.card) (hkB : k ≤ B.card) :
    (∫ t : ℝ in 0..1, prefixMixture (fun S => |thresholdDifference A B k a b S|) T t) =
      a / ((A.card : ℝ) + 1) + b / ((B.card : ℝ) + 1) -
        2 * min a b * jointPatternProbability (A ∩ B).card (A \ B).card (B \ A).card k := by
  have hf : prefixMixture (fun S => |thresholdDifference A B k a b S|) T =
      prefixMixture (fun S => |thresholdDifference A B k a b S|) (A ∪ B) := by
    funext t
    calc
      _ = prefixMixture (fun S => |thresholdDifference A B k a b (S ∩ (A ∪ B))|) T t := by
        apply prefixMixture_congr
        intro S _
        rw [thresholdDifference_inter_union]
      _ = _ := prefixMixture_restrict (fun S => |thresholdDifference A B k a b S|)
        T (A ∪ B) (union_subset hAT hBT) t
  rw [hf]
  exact threshold_integral_exact A B k a b ha hb hkA hkB

theorem threshold_gain_six_zero (A B : Finset V) (hc : (A ∩ B).card = 0)
    (hu : (A \ B).card = 3) (hv : (B \ A).card = 3) :
    (∫ t : ℝ in 0..1, prefixMixture (fun S => |thresholdDifference A B 1 1 1 S|) (A ∪ B) t) / 8 =
      (23 : ℝ) / 560 := by
  have hA : A.card = 3 := by have hh := card_sdiff_add_card_inter A B; omega
  have hB : B.card = 3 := by
    have hh := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at hh
    omega
  rw [threshold_integral_exact A B 1 1 1 (by norm_num) (by norm_num) (by omega) (by omega),
    hA, hB, hc, hu, hv, jointPatternProbability_six_zero]
  norm_num

theorem threshold_gain_six_one (A B : Finset V) (hc : (A ∩ B).card = 1)
    (hu : (A \ B).card = 2) (hv : (B \ A).card = 2) :
    (∫ t : ℝ in 0..1, prefixMixture (fun S => |thresholdDifference A B 1 1 1 S|) (A ∪ B) t) / 7 =
      (3 : ℝ) / 70 := by
  have hA : A.card = 3 := by have hh := card_sdiff_add_card_inter A B; omega
  have hB : B.card = 3 := by
    have hh := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at hh
    omega
  rw [threshold_integral_exact A B 1 1 1 (by norm_num) (by norm_num) (by omega) (by omega),
    hA, hB, hc, hu, hv, jointPatternProbability_six_one]
  norm_num

theorem threshold_gain_six_two (A B : Finset V) (hc : (A ∩ B).card = 2)
    (hu : (A \ B).card = 1) (hv : (B \ A).card = 1) :
    (∫ t : ℝ in 0..1, prefixMixture (fun S => |thresholdDifference A B 1 1 1 S|) (A ∪ B) t) / 6 =
      (7 : ℝ) / 180 := by
  have hA : A.card = 3 := by have hh := card_sdiff_add_card_inter A B; omega
  have hB : B.card = 3 := by
    have hh := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at hh
    omega
  rw [threshold_integral_exact A B 1 1 1 (by norm_num) (by norm_num) (by omega) (by omega),
    hA, hB, hc, hu, hv, jointPatternProbability_six_two]
  norm_num

end DirectionA
