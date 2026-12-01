import DirectionA.FixedOptimalScale
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

namespace DirectionA
open Filter Asymptotics DominationTransfer
open scoped Topology

/-- The first variation of the normalized candidate vanishes at the fixed-k scale. -/
theorem fixed_expansion_stationarity (k : ℕ) :
    let α := fixedScale k
    let b := (1 + Real.sqrt ((k:ℝ)+1))^2
    b*(1-2*α) = k := by
  let α := fixedScale k
  let b := (1 + Real.sqrt ((k:ℝ)+1))^2
  change b*(1-2*α) = k
  have hInv : b*α^2 = 1 := by
    dsimp [b, α, fixedScale]
    have hp : 0 < 1 + Real.sqrt ((k:ℝ)+1) := by positivity
    field_simp
  have hEq : (k:ℝ)*α^2 + 2*α = 1 := fixedScale_equation k
  linear_combination -b*hEq + (k:ℝ)*hInv

/-- Exact normalized remainder. The first-order dependence on the rounding
error e cancels, leaving e only in the coefficient of x³. -/
theorem fixed_candidate_normalized_remainder (d k a : ℕ) (α b x e : ℝ)
    (hAllow : a+k+1 ≤ d) (hValue : b*(α*(1-α)) = 1+(k:ℝ)*α)
    (hSlope : b*(1-2*α) = k) (hd : (d:ℝ)*x = 1) (ha : (a:ℝ)*x = α+e*x) :
    (candidate d k a - (1-b*x))*((1-(a:ℝ)*x+x)*((a:ℝ)*x+x)) =
      x^2 * (b + k + b*(1-e^2)*x) := by
  have hAllowR : (a:ℝ)+k+1 ≤ d := by exact_mod_cast hAllow
  have hDen : 0 < ((d:ℝ)-a+1)*((a:ℝ)+1) :=
    mul_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
  have hCand : (1-candidate d k a)*(((d:ℝ)-a+1)*((a:ℝ)+1)) =
      (d:ℝ)-k+(k:ℝ)*a := by
    unfold candidate
    rw [sub_mul, div_mul_cancel₀ _ hDen.ne']
    ring
  let p := (1-(a:ℝ)*x+x)*((a:ℝ)*x+x)
  have hp : p = (((d:ℝ)-a+1)*((a:ℝ)+1))*x^2 := by
    dsimp [p]
    linear_combination (-((a:ℝ)*x+x))*hd
  have hNum : (1-candidate d k a)*p = (1+(k:ℝ)*α)*x+(k:ℝ)*(e-1)*x^2 := by
    rw [hp, ← mul_assoc, hCand]
    calc
      _ = (1+(k:ℝ)*((a:ℝ)*x))*x-(k:ℝ)*x^2 := by linear_combination x*hd
      _ = _ := by rw [ha]; ring
  change (candidate d k a - (1-b*x))*p = _
  calc
    _ = b*x*p - (1-candidate d k a)*p := by ring
    _ = _ := by
      rw [hNum]
      dsimp [p]
      rw [ha]
      linear_combination x*hValue + e*x^2*hSlope

/-- Fixed-k expansion of the exact domination constant with Oₖ(Δ⁻²) error.
The bound applies to every natural k, including zero. -/
theorem fixed_parameter_constant_expansion_isBigO (k : ℕ) :
    (fun d : ℕ => constant d k - (1 - (1+Real.sqrt ((k:ℝ)+1))^2/(d:ℝ))) =O[atTop]
      (fun d : ℕ => 1/(d:ℝ)^2) := by
  let α := fixedScale k
  let b := (1+Real.sqrt ((k:ℝ)+1))^2
  let B := 2*(k:ℝ)+2
  let x (d : ℕ) := (d:ℝ)⁻¹
  let a (d : ℕ) := optimalParameter d k
  let e (d : ℕ) := (a d : ℝ)-α*d
  let P (d : ℕ) := (1-(a d : ℝ)*x d+x d)*((a d : ℝ)*x d+x d)
  let p₀ := (1-α)*α
  let Q (z : ℝ × ℝ) := b+k+b*(1-z.2^2)*z.1
  have hp₀ : 0 < p₀ := mul_pos (sub_pos.mpr (fixedScale_lt_one k)) (fixedScale_pos k)
  have hOpt : ∀ᶠ d in atTop, a d ∈ optimalParameters d k := by
    filter_upwards [eventually_ge_atTop (2*k+4)] with d hd
    exact (mem_optimalParameters _ _ _).mpr
      ⟨optimalParameter_bounds _ _ hd, (constant_closed_form _ _ hd).symm⟩
  have he : ∀ᶠ d in atTop, |e d| ≤ B := by
    filter_upwards [eventually_ge_atTop (2*k+4),hOpt] with d hd hO
    exact fixed_optimal_linear_error d k (a d) hd hO
  have hx : Tendsto x atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
  have hx0 (d : ℕ) : 0 ≤ x d := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hdX : ∀ᶠ d : ℕ in atTop, (d:ℝ)*x d = 1 := by
    filter_upwards [eventually_ge_atTop 1] with d hd
    exact mul_inv_cancel₀ (by exact_mod_cast (show d ≠ 0 by omega))
  have hAx : ∀ᶠ d in atTop, (a d : ℝ)*x d = α+e d*x d := by
    filter_upwards [hdX] with d hd
    dsimp only [e]
    linear_combination α*hd
  have hEx : Tendsto (fun d => e d*x d) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun d => -B*x d) (h := fun d => B*x d)
    · simpa using (tendsto_const_nhds (x := -B)).mul hx
    · simpa using (tendsto_const_nhds (x := B)).mul hx
    · exact he.mono fun d h => mul_le_mul_of_nonneg_right (abs_le.mp h).1 (hx0 d)
    · exact he.mono fun d h => mul_le_mul_of_nonneg_right (abs_le.mp h).2 (hx0 d)
  have hAxLim : Tendsto (fun d => (a d : ℝ)*x d) atTop (𝓝 α) := by
    have hEq : (fun d => α+e d*x d) =ᶠ[atTop] (fun d => (a d : ℝ)*x d) :=
      hAx.mono fun _ h => h.symm
    apply Tendsto.congr' hEq
    simpa using (tendsto_const_nhds (x := α)).add hEx
  have hP : Tendsto P atTop (𝓝 p₀) := by
    simpa [P,p₀] using (((tendsto_const_nhds (x := (1:ℝ))).sub hAxLim).add hx).mul (hAxLim.add hx)
  let box : Set (ℝ × ℝ) := (Set.Icc 0 1) ×ˢ (Set.Icc (-B) B)
  have hCompact : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hCont : Continuous Q := by dsimp only [Q]; fun_prop
  obtain ⟨L,hL⟩ := hCompact.exists_bound_of_continuousOn hCont.continuousOn
  have hValue : b*(α*(1-α)) = 1+(k:ℝ)*α := by
    simpa only [mul_assoc] using fixedScale_coefficient k
  have hSlope := fixed_expansion_stationarity k
  have hHalf : 0 < p₀/2 := by linarith
  refine isBigO_iff.mpr ⟨L/(p₀/2), ?_⟩
  filter_upwards [hOpt,he,hdX,hAx,hx.eventually_lt_const (by norm_num : (0:ℝ)<1),
    (tendsto_order.mp hP).1 (p₀/2) (by linarith)] with d hO hE hd hA hX hPlo
  obtain ⟨hI,hEq⟩ := (mem_optimalParameters _ _ _).mp hO
  have hAllow : a d+k+1 ≤ d := by
    have hUpper := (Finset.mem_Icc.mp hI).2
    have hLower := (Finset.mem_Icc.mp hI).1
    omega
  have hId := fixed_candidate_normalized_remainder d k (a d) α b (x d) (e d)
    hAllow hValue hSlope hd hA
  change (candidate _ _ _ - (1-b*x d))*P d = (x d)^2*Q (x d,e d) at hId
  rw [hEq] at hId
  have hIn : (x d,e d) ∈ box := ⟨⟨hx0 _,hX.le⟩,abs_le.mp hE⟩
  have hBound : |Q (x d,e d)| ≤ L := by simpa only [Real.norm_eq_abs] using hL _ hIn
  have hAbs := congrArg abs hId
  simp only [abs_mul,abs_of_pos (hHalf.trans hPlo),abs_of_nonneg (sq_nonneg (x d))] at hAbs
  have hCorr : (1+Real.sqrt ((k:ℝ)+1))^2/(d:ℝ) = b*x d := by simp only [b,x,div_eq_mul_inv]
  simp only [Real.norm_eq_abs,hCorr,abs_of_nonneg (by positivity : 0 ≤ 1/(d:ℝ)^2)]
  calc
    _ ≤ ((x d)^2*L)/(p₀/2) := by
      apply (le_div_iff₀ hHalf).mpr
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_left hPlo.le (abs_nonneg _)
        _ = _ := hAbs
        _ ≤ _ := mul_le_mul_of_nonneg_left hBound (sq_nonneg _)
    _ = _ := by simp only [x,one_div,inv_pow]; ring

/-- Fixed-k expansion for the supremum of actual graph ratios. -/
theorem fixed_parameter_extremal_expansion_isBigO (k : ℕ) :
    (fun d : ℕ => cDegenerate d k - (1 - (1+Real.sqrt ((k:ℝ)+1))^2/(d:ℝ))) =O[atTop]
      (fun d : ℕ => 1/(d:ℝ)^2) := by
  apply (fixed_parameter_constant_expansion_isBigO k).congr' _ Filter.EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with d hd
  simp only [main_exact_constant d k hd]

/-- At k=1 the coefficient for the actual forest-domination supremum is 3+2√2. -/
theorem fixed_one_extremal_expansion_isBigO :
    (fun d : ℕ => cDegenerate d 1 - (1 - (3+2*Real.sqrt 2)/(d:ℝ))) =O[atTop]
      (fun d : ℕ => 1/(d:ℝ)^2) := by
  have hCoeff : (1+Real.sqrt 2)^2 = 3+2*Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  simpa only [Nat.cast_one, show (1:ℝ)+1=2 by norm_num, hCoeff] using
    fixed_parameter_extremal_expansion_isBigO 1

end DirectionA
