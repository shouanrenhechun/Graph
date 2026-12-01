import DirectionA.QuantitativeExchange

namespace DirectionA
open Finset
open scoped BigOperators

noncomputable def repairGain {X : Type*} (W : X → ℝ) (σ : X → X) (x : X) : ℝ :=
  max 0 (W (σ x) - W x)

noncomputable def preferredRepair {X : Type*} (W : X → ℝ) (σ : X → X) (x : X) : X := by
  classical exact if W x ≤ W (σ x) then σ x else x

theorem preferredRepair_weight {X : Type*} (W : X → ℝ) (σ : X → X) (x : X) :
    W (preferredRepair W σ x) = W x + repairGain W σ x := by
  classical
  by_cases h : W x ≤ W (σ x)
  · simp only [preferredRepair, ite_eq_left h, repairGain, max_eq_right (sub_nonneg.mpr h)]
    ring
  · simp only [preferredRepair, ite_eq_right h, repairGain,
      max_eq_left (sub_nonpos.mpr (le_of_not_ge h)), add_zero]

theorem preferredRepair_preserves_gain {X : Type*} (W : X → ℝ) (σ τ : X → X)
    (h : ∀ x, repairGain W τ (σ x) = repairGain W τ x) (x : X) :
    repairGain W τ (preferredRepair W σ x) = repairGain W τ x := by
  classical
  unfold preferredRepair
  split_ifs
  · exact h x
  · rfl

/-- A finite sequence of preferred repairs realizes the sum of their original
positive gains whenever each repair preserves every other one's gain. -/
theorem exists_independent_repair {X ι : Type*} [DecidableEq ι]
    (W : X → ℝ) (σ : ι → X → X) (s : Finset ι)
    (hcross : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, repairGain W (σ j) (σ i x) = repairGain W (σ j) x)
    (x : X) : ∃ y : X, W y = W x + ∑ i ∈ s, repairGain W (σ i) x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨x, by simp⟩
  | @insert i s hi ih =>
    have hsub : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ z,
        repairGain W (σ b) (σ a z) = repairGain W (σ b) z := by
      intro a ha b hb hne z
      exact hcross a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hne z
    obtain ⟨y, hy⟩ := ih hsub (preferredRepair W (σ i) x)
    refine ⟨y, ?_⟩
    have hs : (∑ j ∈ s, repairGain W (σ j) (preferredRepair W (σ i) x)) =
        ∑ j ∈ s, repairGain W (σ j) x := by
      apply sum_congr rfl
      intro j hj
      apply preferredRepair_preserves_gain
      exact hcross i (mem_insert_self _ _) j (mem_insert_of_mem hj) (by intro he; exact hi (he ▸ hj))
    rw [hy, hs, preferredRepair_weight W (σ i) x, sum_insert hi]
    ring

theorem independent_repair_pointwise_bound {X ι : Type*} [DecidableEq ι]
    (W : X → ℝ) (σ : ι → X → X) (s : Finset ι) (B : ℝ)
    (hB : ∀ x, W x ≤ B)
    (hcross : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, repairGain W (σ j) (σ i x) = repairGain W (σ j) x)
    (x : X) : (∑ i ∈ s, repairGain W (σ i) x) ≤ B - W x := by
  obtain ⟨y, hy⟩ := exists_independent_repair W σ s hcross x
  have hh := hB y
  linarith

/-- The positive gain of an involution has exactly half its absolute-change sum. -/
theorem involution_gain_sum {X : Type*} [Fintype X] (W : X → ℝ) (σ : X ≃ X)
    (hinv : Function.Involutive σ) :
    2 * (∑ x : X, repairGain W σ x) = ∑ x : X, |W x - W (σ x)| := by
  classical
  have hp : ∀ x, repairGain W σ x + repairGain W σ (σ x) = |W x - W (σ x)| := by
    intro x
    unfold repairGain
    rw [hinv x]
    by_cases h : W x ≤ W (σ x)
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h),
        abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · have hh := (le_of_not_ge h)
      rw [max_eq_left (sub_nonpos.mpr hh), max_eq_right (sub_nonneg.mpr hh),
        abs_of_nonneg (sub_nonneg.mpr hh)]
      ring
  have hs : (∑ x : X, (repairGain W σ x + repairGain W σ (σ x))) =
      ∑ x : X, |W x - W (σ x)| := sum_congr rfl (fun x _ => hp x)
  rw [sum_add_distrib, σ.sum_comp (repairGain W σ)] at hs
  linarith

end DirectionA
