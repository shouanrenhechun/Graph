import DominationTransfer.Extremal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring

set_option maxHeartbeats 800000

namespace DominationTransfer
open Finset ForestBipartite

def qpoly (Δ k : ℕ) (x : ℝ) : ℝ :=
  (k : ℝ) * x ^ 2 + (2 * (Δ : ℝ) - k) * x - (Δ : ℝ) ^ 2 + (2 * k + 1) * Δ

noncomputable def root (Δ k : ℕ) : ℝ :=
  if k = 0 then ((Δ : ℝ) - 1) / 2 else
    (Real.sqrt (4 * ((k : ℝ) + 1) * Δ * ((Δ : ℝ) - 2 * k) + (k : ℝ) ^ 2)
      - 2 * Δ + k) / (2 * k)

noncomputable def optimalParameter (Δ k : ℕ) : ℕ := ⌈root Δ k⌉₊

theorem root_properties (Δ k : ℕ) (hΔ : 2 * k + 4 ≤ Δ) :
    1 < root Δ k ∧ root Δ k < (Δ : ℝ) - k - 1 ∧ qpoly Δ k (root Δ k) = 0 := by
  have hD : (2 : ℝ) * k + 4 ≤ Δ := by exact_mod_cast hΔ
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  by_cases hk : k = 0
  · subst k
    norm_num [root, qpoly]
    constructor
    · nlinarith
    · constructor <;> nlinarith
  · have hkp : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    let R : ℝ := 4 * ((k : ℝ) + 1) * Δ * ((Δ : ℝ) - 2 * k) + (k : ℝ) ^ 2
    let s := Real.sqrt R
    have hrad : 0 ≤ R := by
      dsimp [R]
      have h₁ : 0 ≤ 4 * ((k : ℝ) + 1) * Δ := by positivity
      have h₂ : 0 ≤ (Δ : ℝ) - 2 * k := by linarith
      exact add_nonneg (mul_nonneg h₁ h₂) (sq_nonneg _)
    have hs : 0 ≤ s := Real.sqrt_nonneg _
    have hsq : s ^ 2 = R := Real.sq_sqrt hrad
    have hr : root Δ k * (2 * k) = s - 2 * Δ + k := by
      unfold root
      rw [if_neg hk]
      exact div_mul_cancel₀ _ (by positivity : (2 : ℝ) * k ≠ 0)
    have hsrepr : s = 2 * k * root Δ k + 2 * Δ - k := by linarith
    have hid : (2 * k * root Δ k + 2 * Δ - k) ^ 2 - R =
        4 * k * qpoly Δ k (root Δ k) := by
      unfold qpoly
      dsimp [R]
      ring
    have hq : qpoly Δ k (root Δ k) = 0 := by
      have hh : 4 * k * qpoly Δ k (root Δ k) = 0 := by
        rw [← hid, ← hsrepr, hsq]
        ring
      exact (mul_eq_zero.mp hh).resolve_left (by positivity)
    have hlow : 2 * (Δ : ℝ) - k < s := by
      by_contra hn
      have hp := mul_nonneg (by linarith : 0 ≤ 2 * (Δ : ℝ) - k - s)
        (by linarith : 0 ≤ 2 * (Δ : ℝ) - k + s)
      have hdprod : 0 < (k : ℝ) * Δ * ((Δ : ℝ) - 2 * k - 1) :=
        mul_pos (mul_pos hkp (by linarith)) (by linarith)
      dsimp [R] at hsq
      nlinarith
    have hrpos : 0 < root Δ k := by nlinarith [hr]
    have hq1 : qpoly Δ k 1 < 0 := by
      have he : qpoly Δ k 1 = (Δ : ℝ) * (2 * k + 3 - Δ) := by unfold qpoly; ring
      rw [he]
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
    have hr1 : 1 < root Δ k := by
      by_contra hn
      have hfac : 0 ≤ (k : ℝ) * (1 + root Δ k) + 2 * Δ - k := by
        have hp := mul_nonneg hk0 hrpos.le
        nlinarith
      have hp := mul_nonneg (by linarith : 0 ≤ 1 - root Δ k) hfac
      have he : qpoly Δ k 1 - qpoly Δ k (root Δ k) =
          (1 - root Δ k) * ((k : ℝ) * (1 + root Δ k) + 2 * Δ - k) := by
        unfold qpoly
        ring
      linarith
    let b : ℝ := (Δ : ℝ) - k - 1
    have hb : 0 < b := by dsimp [b]; linarith
    have hqb : 0 < qpoly Δ k b := by
      have he : qpoly Δ k b = ((k : ℝ) + 1) * (b ^ 2 + b + k) := by
        unfold qpoly
        dsimp [b]
        ring
      rw [he]
      exact mul_pos (by positivity) (by nlinarith [sq_nonneg b])
    have hrb : root Δ k < b := by
      by_contra hn
      have hfac : 0 ≤ (k : ℝ) * (root Δ k + b) + 2 * Δ - k := by
        have hp := mul_nonneg hk0 (by linarith : 0 ≤ root Δ k + b)
        linarith
      have hp := mul_nonneg (by linarith : 0 ≤ root Δ k - b) hfac
      have he : qpoly Δ k (root Δ k) - qpoly Δ k b =
          (root Δ k - b) * ((k : ℝ) * (root Δ k + b) + 2 * Δ - k) := by
        unfold qpoly
        ring
      linarith
    exact ⟨hr1, hrb, hq⟩

theorem optimalParameter_bounds (Δ k : ℕ) (hΔ : 2 * k + 4 ≤ Δ) :
    optimalParameter Δ k ∈ Icc 1 (Δ - k - 1) := by
  have hr := root_properties Δ k hΔ
  apply mem_Icc.mpr
  constructor
  · exact Nat.ceil_pos.mpr (by linarith : 0 < root Δ k)
  · apply Nat.ceil_le.mpr
    have hd : ((Δ - k - 1 : ℕ) : ℝ) = (Δ : ℝ) - k - 1 := by
      rw [Nat.sub_sub, Nat.cast_sub (by omega : k + 1 ≤ Δ)]
      push_cast
      ring
    rw [hd]
    exact hr.2.1.le

theorem qpoly_factor (Δ k : ℕ) (hΔ : 2 * k + 4 ≤ Δ) (x : ℝ) :
    qpoly Δ k x = (x - root Δ k) * ((k : ℝ) * (x + root Δ k) + 2 * Δ - k) := by
  have hq := (root_properties Δ k hΔ).2.2
  have he : qpoly Δ k x -
      (x - root Δ k) * ((k : ℝ) * (x + root Δ k) + 2 * Δ - k) = qpoly Δ k (root Δ k) := by
    unfold qpoly
    ring
  linarith

theorem adjacent_difference (Δ k a : ℕ) (ha : a + 1 ≤ Δ - k - 1) :
    candidate Δ k (a + 1) - candidate Δ k a =
      -qpoly Δ k a /
        ((((Δ : ℝ) - a + 1) * ((a : ℝ) + 1)) *
         (((Δ : ℝ) - (a + 1) + 1) * ((a : ℝ) + 2))) := by
  have hda : (a : ℝ) + k + 2 ≤ Δ := by exact_mod_cast (by omega : a + k + 2 ≤ Δ)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h₁ : (Δ : ℝ) - a + 1 ≠ 0 := by linarith
  have h₂ : (Δ : ℝ) - (a + 1) + 1 ≠ 0 := by linarith
  have h₃ : (a : ℝ) + 1 ≠ 0 := by positivity
  have h₄ : (a : ℝ) + 2 ≠ 0 := by positivity
  unfold candidate qpoly
  push_cast
  field_simp [h₁, h₂, h₃, h₄]
  ring

theorem adjacent_sign (Δ k a : ℕ) (hΔ : 2 * k + 4 ≤ Δ) (ha : a + 1 ≤ Δ - k - 1) :
    (a < optimalParameter Δ k → candidate Δ k a ≤ candidate Δ k (a + 1)) ∧
    (optimalParameter Δ k ≤ a → candidate Δ k (a + 1) ≤ candidate Δ k a) := by
  have hr := root_properties Δ k hΔ
  have hd : (2 : ℝ) * k + 4 ≤ Δ := by exact_mod_cast hΔ
  have had : (a : ℝ) + k + 2 ≤ Δ := by exact_mod_cast (by omega : a + k + 2 ≤ Δ)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hden : 0 < (((Δ : ℝ) - a + 1) * ((a : ℝ) + 1)) *
      (((Δ : ℝ) - (a + 1) + 1) * ((a : ℝ) + 2)) := by
    apply mul_pos <;> apply mul_pos <;> first | positivity | linarith
  have hdiff := adjacent_difference Δ k a ha
  rw [qpoly_factor Δ k hΔ] at hdiff
  have hf : 0 ≤ (k : ℝ) * (a + root Δ k) + 2 * Δ - k := by
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    have hp := mul_nonneg hk0 (by linarith : 0 ≤ (a : ℝ) + root Δ k)
    linarith
  constructor
  · intro haopt
    have halow : (a : ℝ) < root Δ k := Nat.lt_ceil.mp haopt
    have hp : (a - root Δ k) * ((k : ℝ) * (a + root Δ k) + 2 * Δ - k) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hf
    have he := div_nonneg (neg_nonneg.mpr hp) hden.le
    linarith
  · intro haopt
    have hceil : root Δ k ≤ (optimalParameter Δ k : ℝ) := Nat.le_ceil _
    have hao : (optimalParameter Δ k : ℝ) ≤ a := by exact_mod_cast haopt
    have hp : 0 ≤ (a - root Δ k) * ((k : ℝ) * (a + root Δ k) + 2 * Δ - k) :=
      mul_nonneg (by linarith) hf
    have he := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) hden.le
    linarith

theorem optimalParameter_maximizes (Δ k : ℕ) (hΔ : 2 * k + 4 ≤ Δ) :
    ∀ b ∈ Icc 1 (Δ - k - 1), candidate Δ k b ≤ candidate Δ k (optimalParameter Δ k) := by
  intro b hb
  have ho := mem_Icc.mp (optimalParameter_bounds Δ k hΔ)
  have hb' := mem_Icc.mp hb
  by_cases hbo : b ≤ optimalParameter Δ k
  · have hi : ∀ m, b ≤ m → m ≤ optimalParameter Δ k → candidate Δ k b ≤ candidate Δ k m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ m hm ih =>
        intro hmo
        exact (ih (by omega)).trans ((adjacent_sign Δ k m hΔ (by omega)).1 (by omega))
    exact hi _ hbo le_rfl
  · have hob : optimalParameter Δ k ≤ b := by omega
    have hi : ∀ m, optimalParameter Δ k ≤ m → m ≤ Δ - k - 1 →
        candidate Δ k m ≤ candidate Δ k (optimalParameter Δ k) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ m hm ih =>
        intro hmΔ
        exact ((adjacent_sign Δ k m hΔ (by omega)).2 hm).trans (ih (by omega))
    exact hi b hob hb'.2

theorem constant_closed_form (Δ k : ℕ) (hΔ : 2 * k + 4 ≤ Δ) :
    constant Δ k = candidate Δ k (optimalParameter Δ k) := by
  rcases constant_attained_or_half Δ k with hh | ⟨a, ha, he⟩
  · have hx := (half_threshold Δ k).mp hh
    omega
  · apply le_antisymm
    · rw [← he]
      exact optimalParameter_maximizes Δ k hΔ a ha
    · exact candidate_le_constant Δ k _ (optimalParameter_bounds Δ k hΔ)

theorem main_closed_form (Δ k : ℕ) (hΔ : 2 * k + 4 ≤ Δ) :
    cDegenerate Δ k = candidate Δ k (optimalParameter Δ k) := by
  rw [main_exact_constant Δ k (by omega), constant_closed_form Δ k hΔ]

theorem all_parameter_closed_form (Δ k : ℕ) (hΔ : 1 ≤ Δ) :
    cDegenerate Δ k = if Δ ≤ 2 * k + 3 then (1 : ℝ) / 2
      else candidate Δ k (optimalParameter Δ k) := by
  rw [main_exact_constant Δ k hΔ]
  by_cases hh : Δ ≤ 2 * k + 3
  · rw [if_pos hh]
    exact (half_threshold Δ k).mpr hh
  · rw [if_neg hh]
    exact constant_closed_form Δ k (by omega)

theorem optimalParameter_zero (Δ : ℕ) :
    optimalParameter Δ 0 = ⌈((Δ : ℝ) - 1) / 2⌉₊ := by
  simp [optimalParameter, root]

end DominationTransfer
