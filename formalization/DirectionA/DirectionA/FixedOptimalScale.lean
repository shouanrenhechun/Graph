import DirectionA.MovingOptimalScale

namespace DirectionA
open Finset ForestBipartite DominationTransfer Filter
open scoped Topology

noncomputable def fixedScale (k : ℕ) : ℝ := 1/(1+Real.sqrt ((k:ℝ)+1))

theorem fixedScale_pos (k : ℕ) : 0<fixedScale k := by
  unfold fixedScale
  positivity

theorem fixedScale_le_half (k : ℕ) : fixedScale k≤1/2 := by
  have hs := Real.sqrt_nonneg ((k:ℝ)+1)
  have hq := Real.sq_sqrt (show (0:ℝ)≤(k:ℝ)+1 by positivity)
  have hOne : 1≤Real.sqrt ((k:ℝ)+1) := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
  unfold fixedScale
  apply (div_le_iff₀ (show 0<1+Real.sqrt ((k:ℝ)+1) by positivity)).mpr
  linarith

theorem fixedScale_lt_one (k : ℕ) : fixedScale k<1 :=
  (fixedScale_le_half k).trans_lt (by norm_num)

theorem fixedScale_equation (k : ℕ) : (k:ℝ)*(fixedScale k)^2+2*fixedScale k=1 := by
  have hs := Real.sqrt_nonneg ((k:ℝ)+1)
  have hq := Real.sq_sqrt (show (0:ℝ)≤(k:ℝ)+1 by positivity)
  unfold fixedScale
  field_simp
  nlinarith

theorem fixedScale_coefficient (k : ℕ) :
    (1+Real.sqrt ((k:ℝ)+1))^2*fixedScale k*(1-fixedScale k)=1+(k:ℝ)*fixedScale k := by
  have hs := Real.sqrt_nonneg ((k:ℝ)+1)
  have hq := Real.sq_sqrt (show (0:ℝ)≤(k:ℝ)+1 by positivity)
  unfold fixedScale
  field_simp
  nlinarith

/-- The fixed-k continuous root lies within an explicit constant of alpha*Delta. -/
theorem fixed_root_linear_error (Δ k : ℕ) (hlarge : 2*k+4≤Δ) :
    abs (root Δ k-fixedScale k*(Δ:ℝ))≤2*(k:ℝ)+1 := by
  let D : ℝ := Δ
  let K : ℝ := k
  let α := fixedScale k
  let r := root Δ k
  let x := α*D
  let F := K*(x+r)+2*D-K
  have hD : 0<D := by dsimp [D]; exact_mod_cast (by omega : 0<Δ)
  have hK : 0≤K := Nat.cast_nonneg _
  have hKD : K≤D := by
    have hh : 2*(k:ℝ)+4≤Δ := by exact_mod_cast hlarge
    dsimp [K,D]
    linarith
  have hα : 0<α := fixedScale_pos k
  have hαOne : α≤1 := (fixedScale_lt_one k).le
  have hr : 0≤r := le_trans (by norm_num) (root_properties Δ k hlarge).1.le
  have hF : D≤F := by
    have hm := mul_nonneg hK (show 0≤x+r by dsimp [x]; positivity)
    dsimp [F]
    linarith
  have hFpos : 0<F := hD.trans_le hF
  have hq : qpoly Δ k x = (2*K+1-K*α)*D := by
    have he := fixedScale_equation k
    change K*α^2+2*α=1 at he
    change K*(α*D)^2+(2*D-K)*(α*D)-D^2+(2*K+1)*D = _
    calc
      _ = (2*K+1-K*α)*D+D^2*(K*α^2+2*α-1) := by ring
      _ = _ := by rw [show K*α^2+2*α-1=0 by linarith]; ring
  have hCoef : 0≤2*K+1-K*α := by
    have hm := mul_le_mul_of_nonneg_left hαOne hK
    linarith
  have hQnonneg : 0≤qpoly Δ k x := by rw [hq]; exact mul_nonneg hCoef hD.le
  have hFactor : qpoly Δ k x=(x-r)*F := qpoly_factor Δ k hlarge x
  have hDiff : 0≤x-r := by
    by_contra hn
    have hh := mul_neg_of_neg_of_pos (show x-r<0 by linarith) hFpos
    rw [← hFactor] at hh
    linarith
  have hUpper : qpoly Δ k x≤(2*K+1)*D := by
    rw [hq]
    have hm := mul_nonneg hK hα.le
    have hmd := mul_nonneg hm hD.le
    nlinarith
  have hMul := mul_le_mul_of_nonneg_left hF hDiff
  have hProd : (x-r)*D≤(2*K+1)*D := by rw [hFactor] at hUpper; linarith
  have hGap : x-r≤2*K+1 := (mul_le_mul_iff_left₀ hD).mp hProd
  rw [abs_sub_comm,abs_of_nonneg hDiff]
  exact hGap

/-- Formula (25), with an explicit bound for all optimal integers, including ties. -/
theorem fixed_optimal_linear_error (Δ k a : ℕ) (hlarge : 2*k+4≤Δ)
    (ha : a∈optimalParameters Δ k) : abs ((a:ℝ)-fixedScale k*Δ)≤2*(k:ℝ)+2 := by
  have hRound := optimal_parameter_root_error Δ k a hlarge ha
  have hRoot := fixed_root_linear_error Δ k hlarge
  calc
    _ = abs (((a:ℝ)-root Δ k)+(root Δ k-fixedScale k*Δ)) := by congr 1; ring
    _ ≤ abs ((a:ℝ)-root Δ k)+abs (root Δ k-fixedScale k*Δ) := abs_add_le _ _
    _ ≤ _ := by linarith

theorem fixed_optimal_linear_isBigO (k : ℕ) (Δ a : ℕ → ℕ)
    (hΔ : Tendsto Δ atTop atTop)
    (ha : ∀ᶠ n in atTop, a n∈optimalParameters (Δ n) k) :
    (fun n => (a n:ℝ)-fixedScale k*Δ n) =O[atTop] (fun _ => (1:ℝ)) := by
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨2*(k:ℝ)+2,?_⟩
  filter_upwards [hΔ.eventually_ge_atTop (2*k+4),ha] with n hn ha'
  simpa only [Real.norm_eq_abs,abs_one,mul_one] using fixed_optimal_linear_error (Δ n) k (a n) hn ha'

end DirectionA
