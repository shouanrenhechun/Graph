import DirectionA.CoreAvoidanceBounds

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def oneAvoidRatio (m r : ℕ) : ℝ := ((m : ℝ) - r) / m

theorem oneAvoidRatio_bounds (m r : ℕ) (hr : r ≤ m) :
    0 ≤ oneAvoidRatio m r ∧ oneAvoidRatio m r ≤ 1 := by
  unfold oneAvoidRatio
  have hh : (r : ℝ) ≤ m := by exact_mod_cast hr
  constructor
  · positivity
  · by_cases hm : m = 0
    · simp [hm]
    · have hp : (0 : ℝ) < m := by exact_mod_cast (Nat.pos_of_ne_zero hm)
      apply (div_le_iff₀ hp).mpr
      have hzero := Nat.cast_nonneg (α := ℝ) r
      linarith

theorem pairAvoidRatio_le_square (m r : ℕ) (hm : 2 ≤ m) (hr : r ≤ m) :
    pairAvoidRatio m r ≤ (oneAvoidRatio m r)^2 := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hrR : (r : ℝ) ≤ m := by exact_mod_cast hr
  have hM : (m : ℝ) ≠ 0 := by linarith
  have hM1 : (m : ℝ) - 1 ≠ 0 := by linarith
  have he : (oneAvoidRatio m r)^2 - pairAvoidRatio m r =
      (r : ℝ) * ((m : ℝ) - r) / ((m : ℝ)^2 * ((m : ℝ) - 1)) := by
    unfold oneAvoidRatio pairAvoidRatio
    field_simp
    <;> ring
  have hp : 0 ≤ (r : ℝ) * ((m : ℝ) - r) / ((m : ℝ)^2 * ((m : ℝ) - 1)) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hrR))
      (mul_nonneg (sq_nonneg _) (by linarith))
  linarith

theorem pairAvoidRatio_le_one (m r : ℕ) (hm : 2 ≤ m) (hr : r ≤ m) :
    pairAvoidRatio m r ≤ oneAvoidRatio m r := by
  have hb := oneAvoidRatio_bounds m r hr
  have hp := pairAvoidRatio_le_square m r hm hr
  nlinarith

theorem cross_min_pair_bound (m r n s : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (hr : r ≤ m) (hs : s ≤ n) :
    min (pairAvoidRatio m r) (pairAvoidRatio n s) ≤ oneAvoidRatio m r * oneAvoidRatio n s := by
  have hm0 := (oneAvoidRatio_bounds m r hr).1
  have hn0 := (oneAvoidRatio_bounds n s hs).1
  have hmp := pairAvoidRatio_le_square m r hm hr
  have hnp := pairAvoidRatio_le_square n s hn hs
  by_cases h : oneAvoidRatio m r ≤ oneAvoidRatio n s
  · have hh := min_le_left (pairAvoidRatio m r) (pairAvoidRatio n s)
    nlinarith
  · have hh := min_le_right (pairAvoidRatio m r) (pairAvoidRatio n s)
    nlinarith

noncomputable def independentAvoidProbability (S E T F : Finset V) (r s : ℕ) : ℝ := by
  classical exact ((((S.powersetCard r) ×ˢ (T.powersetCard s)).filter
    (fun p => Disjoint p.1 E ∧ Disjoint p.2 F)).card : ℝ) /
      (((S.powersetCard r) ×ˢ (T.powersetCard s)).card : ℝ)

/-- Independence is proved from the actual finite product sample space. -/
theorem independentAvoidProbability_product (S E T F : Finset V) (r s : ℕ) :
    independentAvoidProbability S E T F r s = uniformAvoidProbability S E r * uniformAvoidProbability T F s := by
  classical
  have he : ((S.powersetCard r) ×ˢ (T.powersetCard s)).filter
      (fun p => Disjoint p.1 E ∧ Disjoint p.2 F) =
      ((S.powersetCard r).filter (fun A => Disjoint A E)) ×ˢ
        ((T.powersetCard s).filter (fun B => Disjoint B F)) := by
    ext p
    simp only [mem_filter, mem_product]
    tauto
  unfold independentAvoidProbability uniformAvoidProbability
  rw [he, card_product, card_product]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem clean_block_one_avoid_lower {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) {u : K.C} (hc : CleanCoreAt G K.C (goodCores K Δ k) u)
    {x : V} (hx : x ∈ closedWithin G K.C u.val) :
    minimumAvoidProbability Δ k hlarge ≤ uniformAvoidProbability (closedWithin G K.C u.val) {x} (k + 1) := by
  have huGood := hc.1 u (SimpleGraph.Reachable.refl u)
  have hg := (mem_goodCores K Δ k u.val).mp huGood
  have hd := (good_core_data K Δ k hlarge huGood).1
  let m := (closedWithin G K.C u.val).card
  have hm : m = Δ - (K.part u.val).card + 1 := by dsimp [m]; rw [card_closedWithin]; omega
  have hm2 : 2 ≤ m := by dsimp [m]; rw [card_closedWithin]; omega
  have hr : k + 1 ≤ m - 1 := by dsimp [m]; rw [card_closedWithin]; omega
  have hp := minimumAvoidProbability_le Δ k hlarge hg.2.1
  change _ ≤ pairAvoidRatio (Δ - (K.part u.val).card + 1) (k + 1) at hp
  rw [← hm] at hp
  rw [uniformAvoidProbability_one _ hx _ hr]
  exact hp.trans (pairAvoidRatio_le_one m (k + 1) hm2 (by omega))

theorem clean_blocks_independent_avoid_lower {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) {u v : K.C}
    (hu : CleanCoreAt G K.C (goodCores K Δ k) u) (hv : CleanCoreAt G K.C (goodCores K Δ k) v)
    {x y : V} (hx : x ∈ closedWithin G K.C u.val) (hy : y ∈ closedWithin G K.C v.val) :
    minimumAvoidProbability Δ k hlarge ≤ independentAvoidProbability
      (closedWithin G K.C u.val) {x} (closedWithin G K.C v.val) {y} (k + 1) (k + 1) := by
  have hgu := (mem_goodCores K Δ k u.val).mp (hu.1 u (SimpleGraph.Reachable.refl u))
  have hgv := (mem_goodCores K Δ k v.val).mp (hv.1 v (SimpleGraph.Reachable.refl v))
  have hdu := (good_core_data K Δ k hlarge (hu.1 u (SimpleGraph.Reachable.refl u))).1
  have hdv := (good_core_data K Δ k hlarge (hv.1 v (SimpleGraph.Reachable.refl v))).1
  let m := (closedWithin G K.C u.val).card
  let n := (closedWithin G K.C v.val).card
  have hm : m = Δ - (K.part u.val).card + 1 := by dsimp [m]; rw [card_closedWithin]; omega
  have hn : n = Δ - (K.part v.val).card + 1 := by dsimp [n]; rw [card_closedWithin]; omega
  have hm2 : 2 ≤ m := by dsimp [m]; rw [card_closedWithin]; omega
  have hn2 : 2 ≤ n := by dsimp [n]; rw [card_closedWithin]; omega
  have hr : k + 1 ≤ m - 1 := by dsimp [m]; rw [card_closedWithin]; omega
  have hs : k + 1 ≤ n - 1 := by dsimp [n]; rw [card_closedWithin]; omega
  have hp : minimumAvoidProbability Δ k hlarge ≤ min (pairAvoidRatio m (k + 1)) (pairAvoidRatio n (k + 1)) := by
    apply le_min
    · rw [hm]; exact minimumAvoidProbability_le Δ k hlarge hgu.2.1
    · rw [hn]; exact minimumAvoidProbability_le Δ k hlarge hgv.2.1
  rw [independentAvoidProbability_product, uniformAvoidProbability_one _ hx _ hr,
    uniformAvoidProbability_one _ hy _ hs]
  exact hp.trans (cross_min_pair_bound m (k + 1) n (k + 1) hm2 hn2 (by omega) (by omega))

end DirectionA
