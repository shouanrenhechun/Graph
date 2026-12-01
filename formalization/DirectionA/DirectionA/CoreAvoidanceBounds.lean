import DirectionA.UniformCoreSubsets

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def pairAvoidRatio (m r : ℕ) : ℝ :=
  (((m : ℝ) - r) * ((m : ℝ) - r - 1)) / ((m : ℝ) * ((m : ℝ) - 1))

theorem pairAvoidRatio_gt_quarter (m r : ℕ) (hr : 1 ≤ r) (hm : 2 * r + 1 ≤ m) :
    (1 : ℝ) / 4 < pairAvoidRatio m r := by
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hmR : (2 : ℝ) * r + 1 ≤ m := by exact_mod_cast hm
  have hd : 0 < (m : ℝ) * ((m : ℝ) - 1) := by nlinarith
  have hp := mul_nonneg (by linarith : 0 ≤ (m : ℝ) - 2 * r - 1)
    (by linarith : 0 ≤ 3 * (m : ℝ) - 2 * r)
  unfold pairAvoidRatio
  apply (lt_div_iff₀ hd).mpr
  nlinarith

noncomputable def goodPairProbability (Δ k a : ℕ) : ℝ := pairAvoidRatio (Δ - a + 1) (k + 1)

theorem goodPairProbability_formula (Δ k a : ℕ) (hlarge : 2 * k + 4 ≤ Δ)
    (ha : a ∈ optimalParameters Δ k) :
    goodPairProbability Δ k a =
      (((Δ : ℝ) - a - k) * ((Δ : ℝ) - a - k - 1)) /
        (((Δ : ℝ) - a + 1) * ((Δ : ℝ) - a)) := by
  have hb := optimal_parameter_bounds Δ k a hlarge ha
  have haΔ : a ≤ Δ := by omega
  unfold goodPairProbability pairAvoidRatio
  rw [Nat.cast_add, Nat.cast_sub haΔ]
  push_cast
  congr 1 <;> ring

theorem goodPairProbability_gt_quarter (Δ k a : ℕ) (hlarge : 2 * k + 4 ≤ Δ)
    (ha : a ∈ optimalParameters Δ k) : (1 : ℝ) / 4 < goodPairProbability Δ k a := by
  have hb := optimal_parameter_bounds Δ k a hlarge ha
  exact pairAvoidRatio_gt_quarter _ _ (by omega) (by omega)

noncomputable def minimumAvoidProbability (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) : ℝ :=
  ((optimalParameters Δ k).image (goodPairProbability Δ k)).min'
    ((optimalParameters_nonempty Δ k hlarge).image _)

theorem minimumAvoidProbability_gt_quarter (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) :
    (1 : ℝ) / 4 < minimumAvoidProbability Δ k hlarge := by
  classical
  have hm : minimumAvoidProbability Δ k hlarge ∈ (optimalParameters Δ k).image (goodPairProbability Δ k) :=
    Finset.min'_mem _ _
  obtain ⟨a, ha, he⟩ := mem_image.mp hm
  rw [← he]
  exact goodPairProbability_gt_quarter Δ k a hlarge ha

theorem minimumAvoidProbability_le (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) {a : ℕ}
    (ha : a ∈ optimalParameters Δ k) : minimumAvoidProbability Δ k hlarge ≤ goodPairProbability Δ k a := by
  classical
  exact Finset.min'_le _ _ (mem_image.mpr ⟨a, ha, rfl⟩)

/-- The same-block two-distinct-owner probability is an actual finite
uniform subset probability and is bounded below by the paper's p_*. -/
theorem clean_block_two_avoid_lower {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) {u : K.C} (hc : CleanCoreAt G K.C (goodCores K Δ k) u)
    {x y : V} (hx : x ∈ closedWithin G K.C u.val) (hy : y ∈ closedWithin G K.C u.val) (hxy : x ≠ y) :
    minimumAvoidProbability Δ k hlarge ≤ uniformAvoidProbability (closedWithin G K.C u.val) {x, y} (k + 1) := by
  have huGood := hc.1 u (SimpleGraph.Reachable.refl u)
  have hg := (mem_goodCores K Δ k u.val).mp huGood
  have hd := (good_core_data K Δ k hlarge huGood).1
  have hr : k + 1 ≤ (closedWithin G K.C u.val).card - 2 := by rw [card_closedWithin]; omega
  have hm : (closedWithin G K.C u.val).card = Δ - (K.part u.val).card + 1 := by
    rw [card_closedWithin]
    omega
  rw [uniformAvoidProbability_two _ hx hy hxy _ hr]
  change minimumAvoidProbability Δ k hlarge ≤ pairAvoidRatio (closedWithin G K.C u.val).card (k + 1)
  rw [hm]
  exact minimumAvoidProbability_le Δ k hlarge hg.2.1

end DirectionA
