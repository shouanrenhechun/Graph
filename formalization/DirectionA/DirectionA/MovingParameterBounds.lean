import DirectionA.AllParameters

namespace DirectionA
open Finset ForestBipartite DominationTransfer

/-- Exact gap from the moving-parameter upper envelope, before any limit. -/
theorem moving_candidate_gap (Δ k a : ℕ) (hΔ : 1≤Δ) (ha : 1≤a)
    (hallow : a+k+1≤Δ) :
    1-(k:ℝ)/Δ-candidate Δ k a =
      ((Δ:ℝ)*(Δ-2*k)+(k:ℝ)*((a:ℝ)^2-1)) /
        ((Δ:ℝ)*(((Δ:ℝ)-a+1)*((a:ℝ)+1))) := by
  have hD : (0:ℝ)<Δ := by exact_mod_cast (by omega : 0<Δ)
  have hA : (1:ℝ)≤a := by exact_mod_cast ha
  have hB : (a:ℝ)+k+1≤Δ := by exact_mod_cast hallow
  have hK : (0:ℝ)≤k := Nat.cast_nonneg _
  have hN : (0:ℝ)<(Δ:ℝ)-a+1 := by linarith
  unfold DominationTransfer.candidate
  field_simp
  <;> ring

theorem moving_candidate_lt_upper (Δ k a : ℕ) (hlarge : 2*k+4≤Δ)
    (ha : 1≤a) (hallow : a+k+1≤Δ) : candidate Δ k a < 1-(k:ℝ)/Δ := by
  have hD : (0:ℝ)<Δ := by exact_mod_cast (by omega : 0<Δ)
  have hA : (1:ℝ)≤a := by exact_mod_cast ha
  have hB : (a:ℝ)+k+1≤Δ := by exact_mod_cast hallow
  have hK : (0:ℝ)≤k := Nat.cast_nonneg _
  have hL : 2*(k:ℝ)+4≤Δ := by exact_mod_cast hlarge
  have hN : (0:ℝ)<(Δ:ℝ)-a+1 := by linarith
  have hp : 0 < (Δ:ℝ)*(Δ-2*k)+(k:ℝ)*((a:ℝ)^2-1) := by
    have h₁ := mul_pos hD (by linarith : (0:ℝ)<(Δ:ℝ)-2*k)
    have h₂ := mul_nonneg hK (by nlinarith : (0:ℝ)≤(a:ℝ)^2-1)
    linarith
  have hg := moving_candidate_gap Δ k a (by omega) ha hallow
  have hd : 0 < (Δ:ℝ)*(((Δ:ℝ)-a+1)*((a:ℝ)+1)) :=
    mul_pos hD (mul_pos hN (by positivity))
  have hf := div_pos hp hd
  linarith

theorem moving_constant_lt_one_sub_ratio (Δ k : ℕ) (hlarge : 2*k+4≤Δ) :
    constant Δ k < 1-(k:ℝ)/Δ := by
  rcases constant_attained_or_half Δ k with hh | ⟨a,ha,he⟩
  · have hc := constant_gt_half Δ k hlarge
    linarith
  · rw [← he]
    exact moving_candidate_lt_upper Δ k a hlarge (mem_Icc.mp ha).1
      (by have hh := (mem_Icc.mp ha).2; omega)

/-- Paper A5.9, uniformly for every positive degree bound and every k. -/
theorem moving_constant_upper (Δ k : ℕ) (hΔ : 1≤Δ) :
    constant Δ k ≤ max (1/2) (1-(k:ℝ)/Δ) := by
  by_cases hh : Δ≤2*k+3
  · rw [(half_threshold Δ k).mpr hh]
    exact le_max_left _ _
  · exact (moving_constant_lt_one_sub_ratio Δ k (by omega)).le.trans (le_max_right _ _)

/-- A fixed integer test parameter gives a uniform lower error estimate.
It avoids floor/square-root choices when proving the moving-ratio limit. -/
theorem moving_constant_lower (Δ k a : ℕ) (ha : 1≤a)
    (hallow : a+k+1≤Δ) (hsize : 2*a≤Δ) :
    1-(k:ℝ)/Δ-(2/((a:ℝ)+1)+2*(a:ℝ)/Δ) ≤ constant Δ k := by
  let D : ℝ := Δ
  let K : ℝ := k
  let A : ℝ := a
  let N : ℝ := (D-A+1)*(A+1)
  have hD : 0<D := by dsimp [D]; exact_mod_cast (by omega : 0<Δ)
  have hA : 1≤A := by dsimp [A]; exact_mod_cast ha
  have hK : 0≤K := Nat.cast_nonneg _
  have hAK : A+K+1≤D := by dsimp [A,K,D]; exact_mod_cast hallow
  have hS : 2*A≤D := by dsimp [A,D]; exact_mod_cast hsize
  have hKD : K≤D := by linarith
  have hB : 0<D-A+1 := by linarith
  have hAP : 0<A+1 := by linarith
  have hDen : 0<D*N := mul_pos hD (mul_pos hB hAP)
  have hBase : D≤2*(D-A+1) := by linarith
  have h₁ : D^2≤2*D*(D-A+1) := by
    have h := mul_le_mul_of_nonneg_left hBase hD.le
    nlinarith
  have h₂ : D*A^2≤2*A*N := by
    have h := mul_le_mul_of_nonneg_left hBase (show 0≤A*(A+1) by positivity)
    have hn := mul_nonneg hD.le (show 0≤A by linarith)
    dsimp [N]
    nlinarith
  have hNum : D*(D-2*K)+K*(A^2-1) ≤ D^2+D*A^2 := by
    have h := mul_le_mul_of_nonneg_right hKD (sq_nonneg A)
    have hn := mul_nonneg hD.le hK
    nlinarith
  have hFee : (2/(A+1)+2*A/D)*(D*N)=2*D*(D-A+1)+2*A*N := by
    dsimp [N]
    field_simp
    <;> ring
  have hFrac : (D*(D-2*K)+K*(A^2-1))/(D*N) ≤ 2/(A+1)+2*A/D := by
    apply (div_le_iff₀ hDen).mpr
    rw [hFee]
    linarith
  have hGap := moving_candidate_gap Δ k a (by omega) ha hallow
  change 1-K/D-candidate Δ k a = (D*(D-2*K)+K*(A^2-1))/(D*N) at hGap
  have hCand := candidate_le_constant Δ k a (mem_Icc.mpr ⟨ha,by omega⟩)
  change 1-K/D-(2/(A+1)+2*A/D) ≤ constant Δ k
  linarith

end DirectionA
