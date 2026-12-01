import DirectionA.AllParameters
import DirectionA.MovingParameterLimit
import Mathlib.Analysis.Asymptotics.Defs

namespace DirectionA
open Finset ForestBipartite DominationTransfer Filter
open scoped Topology

noncomputable def movingScale (θ : ℝ) : ℝ := Real.sqrt ((1-2*θ)/θ)

noncomputable def movingRootErrorBound (θ M : ℝ) : ℝ :=
  2*(M*((movingScale θ)^2+2)+2*movingScale θ+1)/(θ*movingScale θ)

theorem optimal_parameter_root_error (Δ k a : ℕ) (hlarge : 2*k+4≤Δ)
    (ha : a∈optimalParameters Δ k) : abs ((a:ℝ)-root Δ k) ≤ 1 := by
  have hp := (root_properties Δ k hlarge).1
  have hceil : root Δ k ≤ (optimalParameter Δ k:ℝ) := Nat.le_ceil _
  have hceil' : (optimalParameter Δ k:ℝ)<root Δ k+1 :=
    Nat.ceil_lt_add_one (by linarith)
  rcases (all_optimal_parameters Δ k a hlarge).mp ha with he | ⟨he,htie⟩
  · subst a
    exact (abs_le.mpr ⟨by linarith,by linarith⟩)
  · rw [he]
    push_cast
    exact (abs_le.mpr ⟨by linarith,by linarith⟩)

/-- A finite, uniform root error estimate. The slope k/Delta stays above
theta/2, and the deviation k-theta*Delta is bounded by M. -/
theorem moving_root_sqrt_error_bound (Δ k : ℕ) (θ M : ℝ)
    (hθ : 0<θ) (hθhalf : θ<1/2) (hM : 0≤M) (hlarge : 2*k+4≤Δ)
    (hKlow : θ*(Δ:ℝ)/2≤k) (herror : abs ((k:ℝ)-θ*Δ)≤M) :
    abs (root Δ k-movingScale θ*Real.sqrt (Δ:ℝ)) ≤ movingRootErrorBound θ M := by
  let D : ℝ := Δ
  let K : ℝ := k
  let s := movingScale θ
  let R := Real.sqrt D
  let x := s*R
  let r := root Δ k
  let H := M*(s^2+2)+2*s+1
  let c := θ*s/2
  let t := D*R
  let F := K*(x+r)+2*D-K
  have hD : 1≤D := by dsimp [D]; exact_mod_cast (by omega : 1≤Δ)
  have hDzero : 0≤D := by linarith
  have hK : 0≤K := Nat.cast_nonneg _
  have hKD : K≤D := by
    have hh : 2*(k:ℝ)+4≤Δ := by exact_mod_cast hlarge
    dsimp [K,D]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hs : 0<s := Real.sqrt_pos.mpr (div_pos (by linarith) hθ)
  have hsSq : θ*s^2=1-2*θ := by
    have hh : s^2=(1-2*θ)/θ := Real.sq_sqrt (div_nonneg (by linarith) hθ.le)
    rw [hh]
    field_simp
  have hR : 0≤R := Real.sqrt_nonneg _
  have hRSq : R^2=D := Real.sq_sqrt (by linarith)
  have hRone : 1≤R := by nlinarith
  have hr : 0≤r := le_trans (by norm_num) (root_properties Δ k hlarge).1.le
  have ht : 0<t := mul_pos (by linarith) (by linarith)
  have hc : 0<c := by dsimp [c]; positivity
  have hFlow : c*t≤F := by
    have hm := mul_le_mul_of_nonneg_right hKlow (show 0≤s*R by positivity)
    have hn := mul_nonneg hK hr
    dsimp [F,c,t,x,K,D] at *
    nlinarith
  have hF : 0≤F := (mul_pos hc ht).le.trans hFlow
  have hq : qpoly Δ k x = (K-θ*D)*(s^2+2)*D+(2*D-K)*s*R+D := by
    change K*(s*R)^2+(2*D-K)*(s*R)-D^2+(2*K+1)*D = _
    rw [mul_pow,hRSq]
    calc
      _ = (K-θ*D)*(s^2+2)*D+(2*D-K)*s*R+D+D^2*(θ*s^2+2*θ-1) := by ring
      _ = _ := by rw [show θ*s^2+2*θ-1=0 by linarith]; ring
  have hE : abs ((K-θ*D)*(s^2+2)*D) ≤ M*(s^2+2)*D := by
    rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤s^2+2),abs_of_nonneg hDzero]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right herror (by positivity)) hDzero
  have hP : 0≤(2*D-K)*s*R :=
    mul_nonneg (mul_nonneg (by linarith : 0≤2*D-K) hs.le) hR
  have hPu : (2*D-K)*s*R≤2*D*s*R := by
    have hh := mul_nonneg hK (show 0≤s*R by positivity)
    nlinarith
  have hDR : D≤D*R := by nlinarith
  have hER := mul_le_mul_of_nonneg_left hDR (show 0≤M*(s^2+2) by positivity)
  have hQbound : abs (qpoly Δ k x) ≤ H*t := by
    rw [hq]
    calc
      _ ≤ abs ((K-θ*D)*(s^2+2)*D)+abs ((2*D-K)*s*R)+abs D :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ M*(s^2+2)*D+2*D*s*R+D := by
        rw [abs_of_nonneg hP,abs_of_nonneg hDzero]
        linarith
      _ ≤ M*(s^2+2)*(D*R)+2*D*s*R+D*R := by linarith
      _ = H*t := by dsimp [H,t]; ring
  have hFactor : abs (qpoly Δ k x)=abs (x-r)*F := by
    rw [qpoly_factor Δ k hlarge,abs_mul,abs_of_nonneg hF]
  have hMul := mul_le_mul_of_nonneg_left hFlow (abs_nonneg (x-r))
  have hProd : (abs (x-r)*c)*t≤H*t := by rw [hFactor] at hQbound; nlinarith
  have hCancel : abs (x-r)*c≤H := (mul_le_mul_iff_left₀ ht).mp hProd
  have hBound : movingRootErrorBound θ M*c=H := by
    change (2*H/(θ*s))*(θ*s/2)=H
    field_simp [hθ.ne',hs.ne']
    <;> ring
  rw [← hBound] at hCancel
  have hFinal := (mul_le_mul_iff_left₀ hc).mp hCancel
  simpa only [abs_sub_comm] using hFinal

theorem moving_eventually_large (Δ k : ℕ → ℕ) (θ M : ℝ)
    (hθ : 0<θ) (hθhalf : θ<1/2) (hM : 0≤M)
    (hΔ : Tendsto Δ atTop atTop)
    (herror : ∀ᶠ n in atTop, abs ((k n:ℝ)-θ*Δ n)≤M) :
    ∀ᶠ n in atTop, 2*k n+4≤Δ n := by
  have hDr : Tendsto (fun n => (Δ n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hΔ
  filter_upwards [herror,hDr.eventually_ge_atTop ((2*M+4)/(1-2*θ))] with n he hBound
  have he' := abs_le.mp he
  have hb := (div_le_iff₀ (show 0<1-2*θ by linarith)).mp hBound
  have hh : 2*(k n:ℝ)+4≤Δ n := by nlinarith
  exact_mod_cast hh

/-- A5.10 uniformly over every optimal integer, including tied optima. -/
theorem moving_optimal_sqrt_error (Δ k : ℕ → ℕ) (θ M : ℝ)
    (hθ : 0<θ) (hθhalf : θ<1/2) (hM : 0≤M)
    (hΔ : Tendsto Δ atTop atTop)
    (herror : ∀ᶠ n in atTop, abs ((k n:ℝ)-θ*Δ n)≤M) :
    ∃ B : ℝ, ∀ᶠ n in atTop, ∀ a∈optimalParameters (Δ n) (k n),
      abs ((a:ℝ)-Real.sqrt ((1-2*θ)/θ)*Real.sqrt (Δ n:ℝ))≤B := by
  have hDr : Tendsto (fun n => (Δ n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hΔ
  refine ⟨1+movingRootErrorBound θ M,?_⟩
  filter_upwards [herror,hDr.eventually_ge_atTop ((2*M+4)/(1-2*θ)),
    hDr.eventually_ge_atTop (2*M/θ)] with n he hOne hTwo
  have he' := abs_le.mp he
  have hOne' := (div_le_iff₀ (show 0<1-2*θ by linarith)).mp hOne
  have hTwo' := (div_le_iff₀ hθ).mp hTwo
  have hlargeR : 2*(k n:ℝ)+4≤Δ n := by nlinarith
  have hlarge : 2*k n+4≤Δ n := by exact_mod_cast hlargeR
  have hkLow : θ*(Δ n:ℝ)/2≤k n := by nlinarith
  intro a ha
  have hRound := optimal_parameter_root_error (Δ n) (k n) a hlarge ha
  have hRoot := moving_root_sqrt_error_bound (Δ n) (k n) θ M hθ hθhalf hM hlarge hkLow he
  calc
    _ = abs (((a:ℝ)-root (Δ n) (k n))+
        (root (Δ n) (k n)-movingScale θ*Real.sqrt (Δ n:ℝ))) := by dsimp [movingScale]; congr 1; ring
    _ ≤ abs ((a:ℝ)-root (Δ n) (k n))+
        abs (root (Δ n) (k n)-movingScale θ*Real.sqrt (Δ n:ℝ)) := abs_add_le _ _
    _ ≤ _ := add_le_add hRound hRoot

theorem moving_optimal_sqrt_isBigO (Δ k a : ℕ → ℕ) (θ : ℝ)
    (hθ : 0<θ) (hθhalf : θ<1/2) (hΔ : Tendsto Δ atTop atTop)
    (herror : (fun n => (k n:ℝ)-θ*Δ n) =O[atTop] (fun _ => (1:ℝ)))
    (ha : ∀ᶠ n in atTop, a n∈optimalParameters (Δ n) (k n)) :
    (fun n => (a n:ℝ)-Real.sqrt ((1-2*θ)/θ)*Real.sqrt (Δ n:ℝ)) =O[atTop] (fun _ => (1:ℝ)) := by
  obtain ⟨M,hM,he⟩ := Asymptotics.isBigO_iff'.mp herror
  simp only [Real.norm_eq_abs,abs_one,mul_one] at he
  obtain ⟨B,hB⟩ := moving_optimal_sqrt_error Δ k θ M hθ hθhalf hM.le hΔ he
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨B,?_⟩
  filter_upwards [hB,ha] with n hn ha'
  simpa only [Real.norm_eq_abs,abs_one,mul_one] using hn (a n) ha'

end DirectionA
