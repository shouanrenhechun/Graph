import DirectionA.PaidMatchingDeletion

namespace DirectionA
open Finset ForestBipartite DominationTransfer

/-- An unreduced integer denominator suffices; no numerical approximation or
claim about the reduced denominator is needed. -/
theorem constant_common_denominator (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) :
    ∃ q N : ℕ, 0 < q ∧ q ≤ Δ ^ 2 ∧ (q : ℝ) * constant Δ k = N := by
  let a := optimalParameter Δ k
  have ha := optimal_parameter_bounds Δ k a hlarge (minimum_optimal_parameter Δ k hlarge)
  let q := (Δ - a + 1) * (a + 1)
  let N := k + 1 + a * (Δ - a - k)
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hqbound : q ≤ Δ ^ 2 := by
    have h₁ : Δ - a + 1 ≤ Δ := by omega
    have h₂ : a + 1 ≤ Δ := by omega
    simpa only [pow_two] using Nat.mul_le_mul h₁ h₂
  have hq : (q : ℝ) = ((Δ : ℝ) - a + 1) * ((a : ℝ) + 1) := by
    dsimp [q]
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : a ≤ Δ)]
    norm_num
  have hN : (N : ℝ) = (k : ℝ) + 1 + (a : ℝ) * ((Δ : ℝ) - a - k) := by
    dsimp [N]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul,
      Nat.cast_sub (by omega : k ≤ Δ - a), Nat.cast_sub (by omega : a ≤ Δ)]
    norm_num
  have hden : ((Δ : ℝ) - a + 1) * ((a : ℝ) + 1) ≠ 0 := by
    rw [← hq]
    exact_mod_cast Nat.ne_of_gt hqpos
  refine ⟨q, N, hqpos, hqbound, ?_⟩
  rw [hq, hN, constant_closed_form Δ k hlarge]
  change _ * DominationTransfer.candidate Δ k a = _
  unfold DominationTransfer.candidate
  field_simp [(mul_ne_zero_iff.mp hden).1, (mul_ne_zero_iff.mp hden).2]

/-- Positive local loss clears to a positive integer, including k=0, a=1,
and core degree below k. The min in the actual selection probability is retained. -/
theorem one_le_scaled_positive_localLoss (Δ k a d : ℕ) (hlarge : 2 * k + 4 ≤ Δ)
    (ha : 1 ≤ a) (hd : d + a ≤ Δ) (hpos : 0 < localLoss Δ k a d) :
    1 ≤ 2 * (Δ : ℝ) ^ 3 * localLoss Δ k a d := by
  obtain ⟨q, N, hqpos, hqbound, hqC⟩ := constant_common_denominator Δ k hlarge
  let z : ℤ := (N : ℤ) * ((a : ℤ) + 1) * ((d : ℤ) + 1) -
    (q : ℤ) * a * ((d : ℤ) + 1) +
    (q : ℤ) * min (k + 1) (d + 1) * ((a : ℤ) - 1)
  have hdpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hz : (z : ℝ) = (q : ℝ) * ((d : ℝ) + 1) * localLoss Δ k a d := by
    dsimp [z]
    push_cast
    unfold localLoss selectionProbability
    push_cast
    field_simp
    nlinarith only [congrArg (fun x : ℝ => x * ((a : ℝ) + 1) * ((d : ℝ) + 1)) hqC]
  have hzpos : (0 : ℝ) < z := by
    rw [hz]
    exact mul_pos (mul_pos (by exact_mod_cast hqpos) hdpos) hpos
  have hzint : (0 : ℤ) < z := by exact_mod_cast hzpos
  have hzge : (1 : ℝ) ≤ z := by exact_mod_cast (by omega : (1 : ℤ) ≤ z)
  rw [hz] at hzge
  have hqR : (q : ℝ) ≤ (Δ : ℝ)^2 := by exact_mod_cast hqbound
  have hdR : (d : ℝ) + 1 ≤ Δ := by exact_mod_cast (by omega : d + 1 ≤ Δ)
  have hΔ : (1 : ℝ) ≤ Δ := by exact_mod_cast (by omega : 1 ≤ Δ)
  have hscale : (q : ℝ) * ((d : ℝ) + 1) ≤ 2 * (Δ : ℝ)^3 := by
    have hm := mul_le_mul hqR hdR (by positivity : (0 : ℝ) ≤ d + 1) (sq_nonneg (Δ : ℝ))
    nlinarith
  exact hzge.trans (mul_le_mul_of_nonneg_right hscale hpos.le)

end DirectionA
