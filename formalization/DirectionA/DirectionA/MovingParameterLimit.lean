import DirectionA.MovingParameterBounds
import DominationTransfer.Extremal
import Mathlib.Analysis.SpecificLimits.Basic

namespace DirectionA
open Filter DominationTransfer
open scoped Topology

/-- For a limiting ratio strictly above one half, the exact constant
eventually lies on its half-order plateau. -/
theorem moving_constant_eventually_eq_half (Δ k : ℕ → ℕ) {θ : ℝ}
    (hΔ : Tendsto Δ atTop atTop)
    (hr : Tendsto (fun n => (k n : ℝ) / Δ n) atTop (𝓝 θ)) (hθ : 1/2 < θ) :
    ∀ᶠ n in atTop, constant (Δ n) (k n) = 1/2 := by
  filter_upwards [hΔ.eventually_ge_atTop 1, (tendsto_order.mp hr).1 _ hθ] with n hPos hRatio
  apply le_antisymm _ (half_le_constant _ _)
  calc
    _ ≤ max (1/2) (1 - (k n : ℝ) / Δ n) := moving_constant_upper _ _ hPos
    _ = 1/2 := max_eq_left (by change 1/2 < (k n : ℝ) / Δ n at hRatio; linarith)

/-- Below the transition, each strict lower bound on 1−θ is eventually
attained using a single admissible candidate parameter independent of n. -/
theorem moving_constant_eventually_gt (Δ k : ℕ → ℕ) {θ b : ℝ}
    (hΔ : Tendsto Δ atTop atTop)
    (hr : Tendsto (fun n => (k n : ℝ) / Δ n) atTop (𝓝 θ))
    (hθ : θ < 1/2) (hb : b < 1 - θ) :
    ∀ᶠ n in atTop, b < constant (Δ n) (k n) := by
  have hGap : 0 < 1 - θ - b := by linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (2 / (1 - θ - b))
  let a := m + 1
  have ha : 1 ≤ a := Nat.succ_le_succ (Nat.zero_le m)
  have hm' : 2 / (1 - θ - b) < (a : ℝ) + 1 := by
    dsimp [a]
    push_cast
    linarith
  have hProd := (div_lt_iff₀ hGap).mp hm'
  have hFix : 2 / ((a : ℝ) + 1) < 1 - θ - b :=
    (div_lt_iff₀ (by positivity)).mpr (by nlinarith only [hProd])
  have hDiv : Tendsto (fun n => 2 * (a : ℝ) / Δ n) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (2 * (a : ℝ))).comp hΔ
  have hCand : Tendsto
      (fun n => 1 - (k n : ℝ) / Δ n - (2 / ((a : ℝ) + 1) + 2 * (a : ℝ) / Δ n))
      atTop (𝓝 (1 - θ - (2 / ((a : ℝ) + 1) + 0))) :=
    ((tendsto_const_nhds (x := (1:ℝ))).sub hr).sub
      ((tendsto_const_nhds (x := 2 / ((a : ℝ) + 1))).add hDiv)
  filter_upwards [hΔ.eventually_ge_atTop (2 * (a + 1)), hr.eventually_lt_const hθ,
    (tendsto_order.mp hCand).1 b (by linarith)]
    with n hSize hRatio hLower
  have hPos : 0 < (Δ n : ℝ) := by exact_mod_cast (show 0 < Δ n by omega)
  have hkR : (k n : ℝ) < (1/2) * Δ n := (div_lt_iff₀ hPos).mp hRatio
  have hkN : 2 * k n < Δ n := by
    exact_mod_cast (show 2 * (k n : ℝ) < Δ n by linarith)
  exact hLower.trans_le (moving_constant_lower _ _ a ha (by omega) (by omega))

/-- A5.2.2. For every divergent sequence of degree bounds and every
convergent ratio k/Δ, the limit of the exact constants is max(1/2,1−θ). -/
theorem moving_constant_limit (Δ k : ℕ → ℕ) {θ : ℝ}
    (hΔ : Tendsto Δ atTop atTop)
    (hr : Tendsto (fun n => (k n : ℝ) / Δ n) atTop (𝓝 θ)) :
    Tendsto (fun n => constant (Δ n) (k n)) atTop (𝓝 (max (1/2) (1 - θ))) := by
  have hUpper : Tendsto (fun n => max (1/2) (1 - (k n : ℝ) / Δ n))
      atTop (𝓝 (max (1/2) (1 - θ))) :=
    (tendsto_const_nhds (x := (1:ℝ)/2)).max ((tendsto_const_nhds (x := (1:ℝ))).sub hr)
  apply tendsto_order.mpr
  constructor
  · intro b hb
    by_cases hθ : θ < 1/2
    · rw [max_eq_right (by linarith : (1:ℝ)/2 ≤ 1 - θ)] at hb
      exact moving_constant_eventually_gt Δ k hΔ hr hθ hb
    · rw [max_eq_left (by linarith : 1 - θ ≤ (1:ℝ)/2)] at hb
      exact Eventually.of_forall fun n => hb.trans_le (half_le_constant _ _)
  · intro b hb
    filter_upwards [hΔ.eventually_ge_atTop 1, hUpper.eventually_lt_const hb] with n hPos hBound
    exact (moving_constant_upper _ _ hPos).trans_lt hBound

/-- The same phase transition for the supremum of actual graph ratios. -/
theorem moving_extremal_constant_limit (Δ k : ℕ → ℕ) {θ : ℝ}
    (hΔ : Tendsto Δ atTop atTop)
    (hr : Tendsto (fun n => (k n : ℝ) / Δ n) atTop (𝓝 θ)) :
    Tendsto (fun n => cDegenerate (Δ n) (k n)) atTop (𝓝 (max (1/2) (1 - θ))) := by
  apply (moving_constant_limit Δ k hΔ hr).congr'
  filter_upwards [hΔ.eventually_ge_atTop 1] with n hn
  exact (main_exact_constant (Δ n) (k n) hn).symm

/-- Leading-order limit for each fixed degeneracy parameter. -/
theorem fixed_parameter_constant_limit (k : ℕ) :
    Tendsto (fun Δ => constant Δ k) atTop (𝓝 1) := by
  have h := moving_constant_limit (fun Δ => Δ) (fun _ => k) tendsto_id
    (tendsto_const_div_atTop_nhds_zero_nat (k : ℝ))
  norm_num at h
  exact h

end DirectionA
