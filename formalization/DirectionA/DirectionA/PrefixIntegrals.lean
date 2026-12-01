import DirectionA.QuantitativeExchange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace DirectionA
open Finset ForestBipartite DominationTransfer MeasureTheory
open scoped BigOperators Interval
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def betaMoment (n m : ℕ) : ℝ :=
  ∫ t : ℝ in 0..1, t ^ n * (1 - t) ^ m

theorem betaKernel_continuous (n m : ℕ) :
    Continuous (fun t : ℝ => t ^ n * (1 - t) ^ m) :=
  (continuous_id.pow n).mul ((continuous_const.sub continuous_id).pow m)

theorem betaKernel_integrable (n m : ℕ) :
    IntervalIntegrable (fun t : ℝ => t ^ n * (1 - t) ^ m) volume 0 1 :=
  (betaKernel_continuous n m).intervalIntegrable _ _

theorem betaMoment_zero_right (n : ℕ) : betaMoment n 0 = 1 / ((n : ℝ) + 1) := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => x ^ (n + 1)) (((n : ℝ) + 1) * t ^ n) t := by
    intro t ht
    simpa using hasDerivAt_pow (n + 1) t
  have hi : IntervalIntegrable (fun t : ℝ => ((n : ℝ) + 1) * t ^ n) volume 0 1 :=
    (continuous_const.mul (continuous_id.pow n)).intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [intervalIntegral.integral_const_mul] at he
  simp only [one_pow, zero_pow (by omega : n + 1 ≠ 0), sub_zero] at he
  unfold betaMoment
  simp only [pow_zero, mul_one]
  apply (eq_div_iff (by positivity : (n : ℝ) + 1 ≠ 0)).mpr
  linarith

/-- The integration-by-parts recurrence is proved from the actual
fundamental theorem of calculus for polynomial functions. -/
theorem betaMoment_recurrence (n m : ℕ) :
    ((n : ℝ) + 1) * betaMoment n (m + 1) =
      ((m : ℝ) + 1) * betaMoment (n + 1) m := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => x ^ (n + 1) * (1 - x) ^ (m + 1))
        (((n : ℝ) + 1) * (t ^ n * (1 - t) ^ (m + 1)) -
          ((m : ℝ) + 1) * (t ^ (n + 1) * (1 - t) ^ m)) t := by
    intro t ht
    have h₁ : HasDerivAt (fun x : ℝ => x ^ (n + 1)) (((n : ℝ) + 1) * t ^ n) t := by
      simpa using hasDerivAt_pow (n + 1) t
    have h₂ : HasDerivAt (fun x : ℝ => (1 - x) ^ (m + 1))
        (-(((m : ℝ) + 1) * (1 - t) ^ m)) t := by
      convert ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).fun_pow (m + 1) using 1 <;>
        (try simp) <;> ring
    convert h₁.mul h₂ using 1 <;> ring
  have hi₁ := (betaKernel_integrable n (m + 1)).const_mul ((n : ℝ) + 1)
  have hi₂ := (betaKernel_integrable (n + 1) m).const_mul ((m : ℝ) + 1)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi₁.sub hi₂)
  rw [intervalIntegral.integral_sub hi₁ hi₂,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at he
  simp only [one_pow, sub_self, zero_pow (by omega : m + 1 ≠ 0), mul_zero,
    zero_pow (by omega : n + 1 ≠ 0), sub_zero, zero_mul] at he
  change ((n : ℝ) + 1) * betaMoment n (m + 1) -
    ((m : ℝ) + 1) * betaMoment (n + 1) m = 0 at he
  linarith

/-- The exact beta integral for natural powers; no integral formula is
postulated, and the integral is mathlib's genuine interval integral. -/
theorem betaMoment_factorial (n m : ℕ) :
    betaMoment n m = ((n.factorial : ℝ) * m.factorial) / (n + m + 1).factorial := by
  induction m generalizing n with
  | zero =>
    rw [betaMoment_zero_right]
    have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * n.factorial := by
      rw [Nat.factorial_succ]
      push_cast
      rfl
    simp only [Nat.add_zero, Nat.factorial_zero, Nat.cast_one, mul_one, hfac]
    have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
  | succ m ih =>
    apply mul_left_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0)
    rw [betaMoment_recurrence, ih]
    have hnfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * n.factorial := by
      rw [Nat.factorial_succ]
      push_cast
      rfl
    have hmfac : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * m.factorial := by
      rw [Nat.factorial_succ]
      push_cast
      rfl
    rw [hnfac, hmfac]
    have hi : n + 1 + m + 1 = n + (m + 1) + 1 := by omega
    rw [hi]
    ring

noncomputable def bernsteinMass (n k : ℕ) (t : ℝ) : ℝ :=
  (n.choose k : ℝ) * (t ^ k * (1 - t) ^ (n - k))

theorem bernsteinMass_integrable (n k : ℕ) :
    IntervalIntegrable (bernsteinMass n k) volume 0 1 :=
  (betaKernel_integrable k (n - k)).const_mul _

theorem bernsteinMass_integral (n k : ℕ) (hk : k ≤ n) :
    (∫ t : ℝ in 0..1, bernsteinMass n k t) = 1 / ((n : ℝ) + 1) := by
  unfold bernsteinMass
  rw [intervalIntegral.integral_const_mul]
  change (n.choose k : ℝ) * betaMoment k (n - k) = _
  rw [betaMoment_factorial]
  have hi : k + (n - k) + 1 = n + 1 := by omega
  rw [hi]
  have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * n.factorial := by
    rw [Nat.factorial_succ]
    push_cast
    rfl
  have hchoose : (n.choose k : ℝ) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  rw [hfac]
  have hN : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hp : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  nlinarith [hchoose]

theorem bernsteinMass_nonneg (n k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ bernsteinMass n k t := by
  unfold bernsteinMass
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg ht0 _) (pow_nonneg (by linarith) _))

/-- The exact integral created by the exclusive-neighbour Bernoulli
switch in A3.O.11. -/
theorem bernsteinMass_weighted_integral (n k : ℕ) (hk : k ≤ n) :
    (∫ t : ℝ in 0..1, t * (1 - t) * bernsteinMass n k t) =
      (((k : ℝ) + 1) * ((n : ℝ) - k + 1)) /
        (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
  have hfun : (fun t : ℝ => t * (1 - t) * bernsteinMass n k t) =
      fun t => (n.choose k : ℝ) * (t ^ (k + 1) * (1 - t) ^ (n - k + 1)) := by
    funext t
    unfold bernsteinMass
    rw [pow_succ, pow_succ]
    ring
  rw [hfun, intervalIntegral.integral_const_mul]
  change (n.choose k : ℝ) * betaMoment (k + 1) (n - k + 1) = _
  rw [betaMoment_factorial]
  have hi : k + 1 + (n - k + 1) + 1 = n + 3 := by omega
  rw [hi]
  have hfk : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * k.factorial := by
    rw [Nat.factorial_succ]; push_cast; rfl
  have hfm : ((n - k + 1).factorial : ℝ) = ((n : ℝ) - k + 1) * (n - k).factorial := by
    rw [Nat.factorial_succ]; push_cast; rw [Nat.cast_sub hk]
  have hfn : ((n + 3).factorial : ℝ) =
      ((n : ℝ) + 3) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * n.factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  rw [hfk, hfm, hfn]
  have hchoose : (n.choose k : ℝ) * k.factorial * (n - k).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hprod := congrArg (fun z : ℝ => z * ((k : ℝ) + 1) * ((n : ℝ) - k + 1)) hchoose
  have hN : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
  have h₃ : (n : ℝ) + 3 ≠ 0 := by positivity
  field_simp
  nlinarith [hprod]

end DirectionA
