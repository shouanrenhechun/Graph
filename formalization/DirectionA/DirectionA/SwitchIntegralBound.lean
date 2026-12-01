import DirectionA.SwitchCoordinate

namespace DirectionA
open Finset ForestBipartite DominationTransfer MeasureTheory
open scoped BigOperators Interval
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem weightedBernstein_continuous (n k : ℕ) :
    Continuous (fun t : ℝ => t * (1 - t) * bernsteinMass n k t) :=
  (continuous_id.mul (continuous_const.sub continuous_id)).mul
    ((betaKernel_continuous k (n - k)).const_mul (n.choose k : ℝ))

noncomputable def switchKernel (n k : ℕ) (t : ℝ) : ℝ :=
  t * (1 - t) * (bernsteinMass n k t + if k = 0 then 0 else bernsteinMass n (k - 1) t)

theorem switchKernel_continuous (n k : ℕ) : Continuous (switchKernel n k) := by
  by_cases hk : k = 0
  · have he : switchKernel n k = (fun t => t * (1 - t) * bernsteinMass n k t) := by
      funext t
      simp [switchKernel, hk]
    rw [he]
    exact weightedBernstein_continuous n k
  · have hh := (weightedBernstein_continuous n k).add (weightedBernstein_continuous n (k - 1))
    convert hh using 1
    funext t
    simp [switchKernel, hk, mul_add]

theorem switchKernel_integral (n k : ℕ) :
    (∫ t : ℝ in 0..1, switchKernel n k t) = switchIntegral (n + 2) k := by
  have h₁ := (weightedBernstein_continuous n k).intervalIntegrable (μ := volume) 0 1
  have h₂ := (weightedBernstein_continuous n (k - 1)).intervalIntegrable (μ := volume) 0 1
  by_cases hk : k = 0
  · simp only [switchKernel, switchIntegral, ite_eq_left hk, add_zero, Nat.add_sub_cancel_right]
  · simp only [switchKernel, switchIntegral, ite_eq_right hk, mul_add, Nat.add_sub_cancel_right]
    exact intervalIntegral.integral_add h₁ h₂

/-- Integrating the finite conditional-coordinate bound gives O.11's
two-event integral, for actual subset threshold statistics. -/
theorem threshold_integral_lower (T A B : Finset V) (hA : A ⊆ T) {x : V}
    (hxA : x ∈ A) (hxB : x ∉ B) (k : ℕ) (a b : ℝ) (ha : 0 ≤ a) :
    a * switchIntegral (A.card + 1) k ≤
      ∫ t : ℝ in 0..1, prefixMixture (fun S => |thresholdDifference A B k a b S|) T t := by
  have hlo := ((switchKernel_continuous (A.card - 1) k).const_mul a).intervalIntegrable
    (μ := volume) 0 1
  have hhi := prefixMixture_integrable (fun S => |thresholdDifference A B k a b S|) T
  have hh := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hlo hhi (by
    intro t ht
    simpa only [switchKernel, mul_assoc] using
      threshold_mixture_lower T A B hA hxA hxB k a b ha ht.1 ht.2)
  rw [intervalIntegral.integral_const_mul, switchKernel_integral] at hh
  have hpos : 0 < A.card := card_pos.mpr ⟨x, hxA⟩
  have he : A.card - 1 + 2 = A.card + 1 := by omega
  rwa [he] at hh

end DirectionA
