import DirectionA.PrefixIntegrals

namespace DirectionA
open Finset ForestBipartite DominationTransfer MeasureTheory
open scoped BigOperators Interval

/-- The conditional two-outcome inequality used for a private Bernoulli
coordinate. Both endpoint probabilities are retained. -/
theorem two_point_abs_min {t a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    min t (1 - t) * |a - b| ≤ (1 - t) * |a| + t * |b| := by
  have hm : 0 ≤ min t (1 - t) := le_min ht0 (by linarith)
  have htri : |a - b| ≤ |a| + |b| := by
    calc
      |a - b| = |a + -b| := by rw [sub_eq_add_neg]
      _ ≤ |a| + |-b| := abs_add_le _ _
      _ = _ := by rw [abs_neg]
  have h₁ := mul_le_mul_of_nonneg_left htri hm
  have h₂ := mul_le_mul_of_nonneg_right (min_le_right t (1 - t)) (abs_nonneg a)
  have h₃ := mul_le_mul_of_nonneg_right (min_le_left t (1 - t)) (abs_nonneg b)
  nlinarith

theorem two_point_abs_beta {t a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * (1 - t) * |a - b| ≤ (1 - t) * |a| + t * |b| := by
  have hm : t * (1 - t) ≤ min t (1 - t) := by
    apply le_min <;> nlinarith [sq_nonneg t, sq_nonneg (1 - t)]
  exact (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans (two_point_abs_min ht0 ht1)

/-- The indicator identity underlying the exact joint-prefix gain formula. -/
theorem indicator_abs_identity (wu wv : ℝ) (hwu : 0 ≤ wu) (hwv : 0 ≤ wv) (I J : Bool) :
    |(if I then wu else 0) - (if J then wv else 0)| =
      (if I then wu else 0) + (if J then wv else 0) -
        (if I && J then 2 * min wu wv else 0) := by
  cases I <;> cases J
  · simp
  · simp [abs_of_nonneg hwv]
  · simp [abs_of_nonneg hwu]
  · change |wu - wv| = wu + wv - 2 * min wu wv
    by_cases h : wu ≤ wv
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]
      ring
    · have hh : wv ≤ wu := le_of_not_ge h
      rw [min_eq_right hh, abs_of_nonneg (by linarith)]
      ring

noncomputable def switchIntegral (d k : ℕ) : ℝ :=
  (∫ t : ℝ in 0..1, t * (1 - t) * bernsteinMass (d - 2) k t) +
    if k = 0 then 0 else
      ∫ t : ℝ in 0..1, t * (1 - t) * bernsteinMass (d - 2) (k - 1) t

/-- The full two-event integral in A3.O.11, with the empty k-1 event
correctly omitted when k=0. This identity is connected to actual graph
repair gains in SwitchIntegralBound and GraphPolynomialGain. -/
theorem switchIntegral_formula (d k : ℕ) (hd : 2 * k + 2 ≤ d) :
    switchIntegral d k =
      (((k : ℝ) + 1) * ((d : ℝ) - k - 1) + (k : ℝ) * ((d : ℝ) - k)) /
        (((d : ℝ) - 1) * d * ((d : ℝ) + 1)) := by
  have hd2 : 2 ≤ d := by omega
  have hcast : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := Nat.cast_sub hd2
  have hden : (((d : ℝ) - 2 + 1) * ((d : ℝ) - 2 + 2) * ((d : ℝ) - 2 + 3)) =
      (((d : ℝ) - 1) * d * ((d : ℝ) + 1)) := by ring
  unfold switchIntegral
  rw [bernsteinMass_weighted_integral _ _ (by omega : k ≤ d - 2)]
  by_cases hk : k = 0
  · rw [if_pos hk, hk, hcast]
    push_cast
    rw [hden]
    ring
  · rw [if_neg hk, bernsteinMass_weighted_integral _ _ (by omega : k - 1 ≤ d - 2), hcast,
      Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast
    rw [hden]
    ring

end DirectionA
