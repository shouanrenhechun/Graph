import DirectionA.MovingOptimalScale
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

namespace DirectionA
open Filter Asymptotics DominationTransfer
open scoped Topology

/-- Polynomial remainder in the coordinates x=1/√Δ, e=a−s√Δ, u=k−θΔ. -/
noncomputable def movingExpansionPolynomial (θ s : ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  let x := z.1
  let e := z.2.1
  let u := z.2.2
  θ * (-2*s*e) + 2*θ*s*(e+1-s^2) - u*s +
    (θ*(1-e^2) + 2*θ*s*(-2*s*e) - u*(e-1))*x + 2*θ*s*(1-e^2)*x^2

/-- Exact candidate remainder after the constant and first-order terms cancel. -/
theorem moving_candidate_normalized_remainder (d k a : ℕ) (θ s x e u : ℝ)
    (hAllow : a+k+1 ≤ d) (hScale : θ*s^2 = 1-2*θ)
    (hd : (d:ℝ)*x^2 = 1) (ha : (a:ℝ)*x = s+e*x) (hk : (k:ℝ)*x^2 = θ+u*x^2) :
    (candidate d k a - (1-θ-2*θ*s*x)) *
        ((1-(a:ℝ)*x*x+x^2)*((a:ℝ)*x+x)) =
      x^2 * movingExpansionPolynomial θ s (x,e,u) := by
  have hAllowR : (a:ℝ) + k + 1 ≤ d := by exact_mod_cast hAllow
  have hDen : 0 < ((d:ℝ)-a+1)*((a:ℝ)+1) :=
    mul_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have hCand : (1-candidate d k a)*(((d:ℝ)-a+1)*((a:ℝ)+1)) =
      (d:ℝ)-k+(k:ℝ)*a := by
    unfold candidate
    rw [sub_mul, div_mul_cancel₀ _ hDen.ne']
    ring
  let p := (1-(a:ℝ)*x*x+x^2)*((a:ℝ)*x+x)
  have hp : p = (((d:ℝ)-a+1)*((a:ℝ)+1))*x^3 := by
    dsimp [p]
    linear_combination (-((a:ℝ)*x+x))*hd
  have hNum : (1-candidate d k a)*p =
      (θ+u*x^2)*(s+e*x) + x*(1-θ-u*x^2) := by
    rw [hp, ← mul_assoc, hCand]
    calc
      _ = ((k:ℝ)*x^2)*((a:ℝ)*x) + x*(1-(k:ℝ)*x^2) := by linear_combination x*hd
      _ = _ := by rw [hk,ha]; ring
  have hp' : p = (1-s*x+(1-e)*x^2)*(s+(e+1)*x) := by
    dsimp [p]
    rw [ha]
    ring
  change (candidate d k a - (1-θ-2*θ*s*x))*p = _
  calc
    _ = (θ+2*θ*s*x)*p - (1-candidate d k a)*p := by ring
    _ = _ := by
      rw [hNum,hp']
      unfold movingExpansionPolynomial
      dsimp only
      linear_combination x*hScale

/-- A5.11. With k−θΔ bounded, the error after the explicit square-root
correction is genuinely O(1/Δ) along every divergent degree sequence. -/
theorem moving_constant_expansion_isBigO (Δ k : ℕ → ℕ) (θ : ℝ)
    (hθ : 0 < θ) (hθhalf : θ < 1/2) (hΔ : Tendsto Δ atTop atTop)
    (hError : (fun n => (k n : ℝ)-θ*Δ n) =O[atTop] (fun _ => (1:ℝ))) :
    (fun n => constant (Δ n) (k n) -
      (1-θ-2*Real.sqrt (θ*(1-2*θ))/Real.sqrt (Δ n))) =O[atTop]
      (fun n => 1/(Δ n : ℝ)) := by
  let s := Real.sqrt ((1-2*θ)/θ)
  let r (n : ℕ) := Real.sqrt (Δ n)
  let x (n : ℕ) := (r n)⁻¹
  let a (n : ℕ) := optimalParameter (Δ n) (k n)
  let e (n : ℕ) := (a n : ℝ) - s*r n
  let u (n : ℕ) := (k n : ℝ) - θ*Δ n
  let P (n : ℕ) := (1-(a n : ℝ)*x n*x n+(x n)^2)*((a n : ℝ)*x n+x n)
  have hRad : 0 < (1-2*θ)/θ := div_pos (by linarith) hθ
  have hs : 0 < s := Real.sqrt_pos.mpr hRad
  have hSq : θ*s^2 = 1-2*θ := by
    rw [show s^2 = (1-2*θ)/θ from Real.sq_sqrt hRad.le]
    field_simp
  have hCoef : Real.sqrt (θ*(1-2*θ)) = θ*s := by
    calc
      _ = Real.sqrt ((θ*s)^2) := by congr 1; linear_combination -θ*hSq
      _ = _ := Real.sqrt_sq (mul_nonneg hθ.le hs.le)
  obtain ⟨M,hM,hErr⟩ := isBigO_iff'.mp hError
  have hu : ∀ᶠ n in atTop, |u n| ≤ M := by simpa [u, Real.norm_eq_abs] using hErr
  have hLarge := moving_eventually_large Δ k θ M hθ hθhalf hM.le hΔ hu
  obtain ⟨B,hOptBound⟩ := moving_optimal_sqrt_error Δ k θ M hθ hθhalf hM.le hΔ hu
  have hOpt : ∀ᶠ n in atTop, a n ∈ optimalParameters (Δ n) (k n) := by
    filter_upwards [hLarge] with n hn
    exact (mem_optimalParameters _ _ _).mpr
      ⟨optimalParameter_bounds _ _ hn, (constant_closed_form _ _ hn).symm⟩
  have he : ∀ᶠ n in atTop, |e n| ≤ B := by
    filter_upwards [hOpt,hOptBound] with n h₁ h₂
    exact h₂ _ h₁
  have hDreal : Tendsto (fun n => (Δ n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hΔ
  have hr : Tendsto r atTop atTop := Real.tendsto_sqrt_atTop.comp hDreal
  have hx : Tendsto x atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hr
  have hx0 (n : ℕ) : 0 ≤ x n := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hRpos : ∀ᶠ n in atTop, 0 < r n :=
    (hr.eventually_ge_atTop 1).mono fun _ hn => zero_lt_one.trans_le hn
  have hAx : ∀ᶠ n in atTop, (a n : ℝ)*x n = s+e n*x n := by
    filter_upwards [hRpos] with n hn
    dsimp only [x,e]
    field_simp [hn.ne']
    <;> ring
  have hEx : Tendsto (fun n => e n*x n) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun n => -B*x n) (h := fun n => B*x n)
    · simpa using (tendsto_const_nhds (x := -B)).mul hx
    · simpa using (tendsto_const_nhds (x := B)).mul hx
    · exact he.mono fun n hn => mul_le_mul_of_nonneg_right (abs_le.mp hn).1 (hx0 n)
    · exact he.mono fun n hn => mul_le_mul_of_nonneg_right (abs_le.mp hn).2 (hx0 n)
  have hAxLim : Tendsto (fun n => (a n : ℝ)*x n) atTop (𝓝 s) := by
    have hEq : (fun n => s+e n*x n) =ᶠ[atTop] (fun n => (a n : ℝ)*x n) :=
      hAx.mono fun _ hn => hn.symm
    apply Tendsto.congr' hEq
    simpa using (tendsto_const_nhds (x := s)).add hEx
  have hP : Tendsto P atTop (𝓝 s) := by
    simpa [P] using (((tendsto_const_nhds (x := (1:ℝ))).sub (hAxLim.mul hx)).add
      (hx.pow 2)).mul (hAxLim.add hx)
  let box : Set (ℝ × ℝ × ℝ) := (Set.Icc 0 1) ×ˢ ((Set.Icc (-B) B) ×ˢ (Set.Icc (-M) M))
  have hCompact : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hCont : Continuous (movingExpansionPolynomial θ s) := by
    unfold movingExpansionPolynomial
    fun_prop
  obtain ⟨L,hL⟩ := hCompact.exists_bound_of_continuousOn hCont.continuousOn
  have hsHalf : 0 < s/2 := by linarith
  apply isBigO_iff.mpr
  refine ⟨L/(s/2), ?_⟩
  filter_upwards [hOpt, hu, he, hAx, hRpos, hΔ.eventually_ge_atTop 1,
    hx.eventually_lt_const (by norm_num : (0:ℝ)<1), (tendsto_order.mp hP).1 (s/2) (by linarith)]
    with n hO hU hE hA hR hD hX hPlo
  obtain ⟨hI,hEq⟩ := (mem_optimalParameters _ _ _).mp hO
  have hdPos : (0:ℝ) < Δ n := by exact_mod_cast (show 0 < Δ n by omega)
  have hxSq : (x n)^2 = 1/(Δ n : ℝ) := by
    simp only [x,r,inv_pow,Real.sq_sqrt (Nat.cast_nonneg _),one_div]
  have hd : (Δ n : ℝ)*(x n)^2 = 1 := by rw [hxSq]; field_simp
  have hk : (k n : ℝ)*(x n)^2 = θ+u n*(x n)^2 := by
    dsimp only [u]
    linear_combination θ*hd
  have hAllow : a n+k n+1 ≤ Δ n := by
    have hUpper := (Finset.mem_Icc.mp hI).2
    have hLower := (Finset.mem_Icc.mp hI).1
    omega
  have hId := moving_candidate_normalized_remainder _ _ _ θ s _ _ _ hAllow hSq hd hA hk
  change (candidate _ _ _ - (1-θ-2*θ*s*x n))*P n =
    (x n)^2 * movingExpansionPolynomial θ s (x n,e n,u n) at hId
  rw [hEq] at hId
  have hIn : (x n,e n,u n) ∈ box := ⟨⟨hx0 _,hX.le⟩,abs_le.mp hE,abs_le.mp hU⟩
  have hBound : |movingExpansionPolynomial θ s (x n,e n,u n)| ≤ L := by
    simpa only [Real.norm_eq_abs] using hL _ hIn
  have hAbs := congrArg abs hId
  simp only [abs_mul,abs_of_pos (hsHalf.trans hPlo),
    abs_of_nonneg (sq_nonneg (x n))] at hAbs
  have hCorr : 2*Real.sqrt (θ*(1-2*θ))/Real.sqrt (Δ n) = 2*θ*s*x n := by
    rw [hCoef]
    dsimp only [x,r]
    ring
  simp only [Real.norm_eq_abs, hCorr, abs_of_nonneg (div_nonneg zero_le_one hdPos.le)]
  calc
    _ ≤ ((x n)^2*L)/(s/2) := by
      apply (le_div_iff₀ hsHalf).mpr
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left hPlo.le (abs_nonneg _)
        _ = _ := hAbs
        _ ≤ _ := mul_le_mul_of_nonneg_left hBound (sq_nonneg _)
    _ = _ := by rw [hxSq]; ring

/-- The same second-order expansion for the supremum of actual graph ratios. -/
theorem moving_extremal_constant_expansion_isBigO (Δ k : ℕ → ℕ) (θ : ℝ)
    (hθ : 0 < θ) (hθhalf : θ < 1/2) (hΔ : Tendsto Δ atTop atTop)
    (hError : (fun n => (k n : ℝ)-θ*Δ n) =O[atTop] (fun _ => (1:ℝ))) :
    (fun n => cDegenerate (Δ n) (k n) -
      (1-θ-2*Real.sqrt (θ*(1-2*θ))/Real.sqrt (Δ n))) =O[atTop]
      (fun n => 1/(Δ n : ℝ)) := by
  apply (moving_constant_expansion_isBigO Δ k θ hθ hθhalf hΔ hError).congr' _ Filter.EventuallyEq.rfl
  filter_upwards [hΔ.eventually_ge_atTop 1] with n hn
  simp only [main_exact_constant (Δ n) (k n) hn]

end DirectionA
