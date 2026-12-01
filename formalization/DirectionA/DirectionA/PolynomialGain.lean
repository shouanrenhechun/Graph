import DirectionA.SwitchGain
import DirectionA.AllParameters

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators

theorem switchIntegral_first_lower (d k : ℕ) (hd : 2 * k + 2 ≤ d) :
    ((k : ℝ) + 1) / (2 * ((d : ℝ) ^ 2 - 1)) ≤ switchIntegral d k := by
  rw [switchIntegral_formula d k hd]
  have hdR : (2 : ℝ) * k + 2 ≤ d := by exact_mod_cast hd
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hd0 : (0 : ℝ) < d := by linarith
  have hsq : 0 < (d : ℝ) ^ 2 - 1 := by nlinarith
  have hnum : ((k : ℝ) + 1) * d / 2 ≤
      ((k : ℝ) + 1) * ((d : ℝ) - k - 1) + (k : ℝ) * ((d : ℝ) - k) := by
    have h₁ := mul_nonneg (by linarith : 0 ≤ (k : ℝ) + 1)
      (by linarith : 0 ≤ (d : ℝ) - k - 1 - d / 2)
    have h₂ := mul_nonneg hk (by linarith : 0 ≤ (d : ℝ) - k)
    nlinarith
  have hdiv : ((k : ℝ) + 1) / 2 ≤
      (((k : ℝ) + 1) * ((d : ℝ) - k - 1) + (k : ℝ) * ((d : ℝ) - k)) / d := by
    apply (le_div_iff₀ hd0).mpr
    nlinarith
  have he : ((d : ℝ) - 1) * d * ((d : ℝ) + 1) = d * ((d : ℝ) ^ 2 - 1) := by ring
  rw [he, ← div_div, ← div_div]
  exact div_le_div_of_nonneg_right hdiv hsq.le

theorem switchIntegral_uniform_lower (D d k : ℕ) (hd : 2 * k + 2 ≤ d) (hdD : d ≤ D) :
    ((k : ℝ) + 1) / (2 * ((D : ℝ) ^ 2 - 1)) ≤ switchIntegral d k := by
  have h₁ := switchIntegral_first_lower d k hd
  have hdR : (2 : ℝ) ≤ d := by exact_mod_cast (by omega : 2 ≤ d)
  have hD : (d : ℝ) ≤ D := by exact_mod_cast hdD
  have hden : 0 < 2 * ((d : ℝ) ^ 2 - 1) := by nlinarith
  have hdenle : 2 * ((d : ℝ) ^ 2 - 1) ≤ 2 * ((D : ℝ) ^ 2 - 1) := by nlinarith
  exact (div_le_div_of_nonneg_left (by positivity) hden hdenle).trans h₁

noncomputable def uniformSwitchCoefficient (D k : ℕ) (wmin : ℝ) : ℝ :=
  wmin * ((k : ℝ) + 1) / (4 * D * ((D : ℝ) ^ 2 - 1))

theorem uniformSwitchCoefficient_pos (D k : ℕ) {wmin : ℝ}
    (hD : 2 ≤ D) (hw : 0 < wmin) : 0 < uniformSwitchCoefficient D k wmin := by
  have hDR : (2 : ℝ) ≤ D := by exact_mod_cast hD
  unfold uniformSwitchCoefficient
  apply div_pos (mul_pos hw (by positivity))
  apply mul_pos (by positivity)
  nlinarith

/-- The analytic/arithmetic lower bound of A3.O.12, derived from the
actual two-event integral. Its connection to actual graph-order repair
is proved in GraphPolynomialGain. -/
theorem uniform_switch_gain_lower (D d k r : ℕ) (w wmin : ℝ)
    (hd : 2 * k + 2 ≤ d) (hdD : d ≤ D) (hr : 1 ≤ r) (hrD : r ≤ 2 * D)
    (hwmin : 0 ≤ wmin) (hw : wmin ≤ w) :
    uniformSwitchCoefficient D k wmin ≤ w * switchIntegral d k / r := by
  have hDR : (2 : ℝ) ≤ D := by exact_mod_cast (by omega : 2 ≤ D)
  have hrR : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hrDR : (r : ℝ) ≤ 2 * D := by exact_mod_cast hrD
  have hden : 0 < (D : ℝ) ^ 2 - 1 := by nlinarith
  have hlow := switchIntegral_uniform_lower D d k hd hdD
  have hbase : 0 ≤ ((k : ℝ) + 1) / (2 * ((D : ℝ) ^ 2 - 1)) := by positivity
  have hS : 0 ≤ switchIntegral d k := hbase.trans hlow
  have hw0 : 0 ≤ w := hwmin.trans hw
  have hprod : wmin * (((k : ℝ) + 1) / (2 * ((D : ℝ) ^ 2 - 1))) ≤ w * switchIntegral d k :=
    (mul_le_mul_of_nonneg_left hlow hwmin).trans (mul_le_mul_of_nonneg_right hw hS)
  calc
    uniformSwitchCoefficient D k wmin =
        (wmin * (((k : ℝ) + 1) / (2 * ((D : ℝ) ^ 2 - 1)))) / (2 * D) := by
      unfold uniformSwitchCoefficient
      have hD0 : (D : ℝ) ≠ 0 := by linarith
      field_simp [hD0, hden.ne']
      ring
    _ ≤ (w * switchIntegral d k) / (2 * D) := div_le_div_of_nonneg_right hprod (by positivity)
    _ ≤ (w * switchIntegral d k) / r :=
      div_le_div_of_nonneg_left (mul_nonneg hw0 hS) hrR hrDR

/-- The ratio A/w_- <= 4 follows from the already-proved complete
optimizer set; no numerical table or extra ratio assumption is needed. -/
theorem optimal_leaf_weight_ratio (Δ k a b : ℕ) (hΔ : 2 * k + 4 ≤ Δ)
    (ha : a ∈ optimalParameters Δ k) (hb : b ∈ optimalParameters Δ k) :
    (a : ℝ) + 1 ≤ 4 * ((b : ℝ) - 1) := by
  have hab := (optimal_parameters_within_one Δ k a b hΔ ha hb).1
  have hb2 := (optimal_parameter_bounds Δ k b hΔ hb).1
  have hr : (a : ℝ) ≤ b + 1 := by exact_mod_cast hab
  have hr2 : (2 : ℝ) ≤ b := by exact_mod_cast hb2
  linarith

noncomputable def radiusThreeCost (D : ℕ) : ℝ :=
  2 * ∑ j ∈ range 4, ((D : ℝ) - 1) ^ j

theorem radiusThreeCost_polynomial (D : ℕ) :
    radiusThreeCost D = 2 * D * ((D : ℝ) ^ 2 - 2 * D + 2) := by
  unfold radiusThreeCost
  simp only [sum_range_succ, range_zero, sum_empty]
  ring

/-- The exchange term in A3.O.16 is bounded by 32 Delta^6. The graph
gain connection is proved in GraphPolynomialGain. This is not the complete
deletion theorem, which has two other costs and structural certificates. -/
theorem exchange_cost_polynomial_bound (Δ D k : ℕ) (A wmin : ℝ)
    (hD : 2 ≤ D) (hDΔ : D ≤ Δ) (hw : 0 < wmin) (hA : 0 ≤ A) (hAw : A ≤ 4 * wmin) :
    A * radiusThreeCost D / uniformSwitchCoefficient D k wmin ≤ 32 * (Δ : ℝ) ^ 6 := by
  have hDR : (2 : ℝ) ≤ D := by exact_mod_cast hD
  have hDΔR : (D : ℝ) ≤ Δ := by exact_mod_cast hDΔ
  have hgain := uniformSwitchCoefficient_pos D k hD hw
  have hd0 : (0 : ℝ) < D := by linarith
  have hs : 0 ≤ (D : ℝ) ^ 2 - 1 := by nlinarith
  have ht : 0 ≤ (D : ℝ) ^ 2 - 2 * D + 2 := by nlinarith [sq_nonneg ((D : ℝ) - 1)]
  have hpoly : (D : ℝ) ^ 2 * ((D : ℝ) ^ 2 - 1) * ((D : ℝ) ^ 2 - 2 * D + 2) ≤ (Δ : ℝ) ^ 6 := by
    have h₁ : (D : ℝ) ^ 2 * ((D : ℝ) ^ 2 - 1) ≤ (D : ℝ) ^ 4 := by nlinarith [sq_nonneg (D : ℝ)]
    have h₂ := mul_le_mul_of_nonneg_right h₁ ht
    have h₃ : (D : ℝ) ^ 4 * ((D : ℝ) ^ 2 - 2 * D + 2) ≤ (D : ℝ) ^ 6 := by
      have hh := mul_nonneg (pow_nonneg hd0.le 4) (by linarith : 0 ≤ 2 * (D : ℝ) - 2)
      nlinarith
    have h₄ : (D : ℝ) ^ 6 ≤ (Δ : ℝ) ^ 6 := pow_le_pow_left₀ hd0.le hDΔR 6
    exact h₂.trans (h₃.trans h₄)
  have hCost : 0 ≤ radiusThreeCost D := by rw [radiusThreeCost_polynomial]; positivity
  have hnum := mul_le_mul_of_nonneg_right hAw hCost
  apply (div_le_iff₀ hgain).mpr
  unfold uniformSwitchCoefficient
  rw [← mul_div_assoc]
  rw [radiusThreeCost_polynomial] at hnum
  have hden : 0 < 4 * (D : ℝ) * ((D : ℝ) ^ 2 - 1) := by
    apply mul_pos (by positivity)
    nlinarith
  apply (le_div_iff₀ hden).mpr
  rw [radiusThreeCost_polynomial]
  have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by have hh := Nat.cast_nonneg (α := ℝ) k; linarith
  have hbound := mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ 32 * wmin)
  have hboundk := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 32 * (Δ : ℝ) ^ 6 * wmin)
  nlinarith [mul_le_mul_of_nonneg_right hnum hden.le]

end DirectionA
