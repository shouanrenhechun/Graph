import ForestBipartite.Extremal
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring

namespace ForestBipartite
open Finset

noncomputable def root (Δ : ℕ) : ℝ :=
  (Real.sqrt (8 * (Δ : ℝ) * ((Δ : ℝ) - 2) + 1) - 2 * Δ + 1) / 2

noncomputable def optimalParameter (Δ : ℕ) : ℕ := ⌈root Δ⌉₊

def qpoly (Δ : ℕ) (x : ℝ) : ℝ :=
  x ^ 2 + (2 * (Δ : ℝ) - 1) * x - (Δ : ℝ) ^ 2 + 3 * Δ

theorem root_properties (Δ : ℕ) (hΔ : 4 ≤ Δ) :
    0 < root Δ ∧ root Δ < (Δ : ℝ) - 2 ∧ qpoly Δ (root Δ) = 0 := by
  have hD : (4 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  let s := Real.sqrt (8 * (Δ : ℝ) * ((Δ : ℝ) - 2) + 1)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hrad : 0 ≤ 8 * (Δ : ℝ) * ((Δ : ℝ) - 2) + 1 := by nlinarith
  have hsq : s ^ 2 = 8 * (Δ : ℝ) * ((Δ : ℝ) - 2) + 1 := Real.sq_sqrt hrad
  have hlow : 2 * (Δ : ℝ) - 1 < s := by
    by_contra hn
    have hp := mul_nonneg (by linarith : 0 ≤ 2 * (Δ : ℝ) - 1 - s)
      (by linarith : 0 ≤ 2 * (Δ : ℝ) - 1 + s)
    have hdprod : 0 < (Δ : ℝ) * ((Δ : ℝ) - 3) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hupp : s < 4 * (Δ : ℝ) - 5 := by
    by_contra hn
    have hp := mul_nonneg (by linarith : 0 ≤ s - (4 * (Δ : ℝ) - 5))
      (by linarith : 0 ≤ s + (4 * (Δ : ℝ) - 5))
    nlinarith [sq_nonneg ((Δ : ℝ) - 3 / 2)]
  have hr : root Δ = (s - 2 * Δ + 1) / 2 := rfl
  refine ⟨by rw [hr]; linarith, by rw [hr]; linarith, ?_⟩
  unfold qpoly
  rw [hr]
  nlinarith

theorem optimalParameter_bounds (Δ : ℕ) (hΔ : 4 ≤ Δ) :
    optimalParameter Δ ∈ Icc 1 (Δ - 2) := by
  have hr := root_properties Δ hΔ
  apply mem_Icc.mpr
  constructor
  · exact Nat.ceil_pos.mpr hr.1
  · apply Nat.ceil_le.mpr
    have hd : ((Δ - 2 : ℕ) : ℝ) = (Δ : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ Δ)]
      norm_num
    rw [hd]
    exact hr.2.1.le

theorem qpoly_factor (Δ : ℕ) (hΔ : 4 ≤ Δ) (x : ℝ) :
    qpoly Δ x = (x - root Δ) * (x + root Δ + 2 * Δ - 1) := by
  have hroot := (root_properties Δ hΔ).2.2
  unfold qpoly at *
  nlinarith

theorem adjacent_difference (Δ a : ℕ) (ha : a + 1 ≤ Δ - 2) :
    candidate Δ (a + 1) - candidate Δ a =
      -qpoly Δ a /
        ((((Δ : ℝ) - a + 1) * ((a : ℝ) + 1)) *
         (((Δ : ℝ) - (a + 1) + 1) * ((a : ℝ) + 2))) := by
  have hda : (a : ℝ) + 1 ≤ (Δ : ℝ) - 2 := by
    have hh : a + 1 + 2 ≤ Δ := by omega
    have hh' : (a : ℝ) + 1 + 2 ≤ Δ := by exact_mod_cast hh
    linarith
  have h₁ : (Δ : ℝ) - a + 1 ≠ 0 := by linarith
  have h₂ : (Δ : ℝ) - (a + 1) + 1 ≠ 0 := by linarith
  have h₃ : (a : ℝ) + 1 ≠ 0 := by positivity
  have h₄ : (a : ℝ) + 2 ≠ 0 := by positivity
  unfold candidate qpoly
  push_cast
  field_simp [h₁, h₂, h₃, h₄]
  ring

theorem adjacent_sign (Δ a : ℕ) (hΔ : 4 ≤ Δ) (ha : a + 1 ≤ Δ - 2) :
    (a < optimalParameter Δ → candidate Δ a ≤ candidate Δ (a + 1)) ∧
    (optimalParameter Δ ≤ a → candidate Δ (a + 1) ≤ candidate Δ a) := by
  have hr := root_properties Δ hΔ
  have hd : (4 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have had : (a : ℝ) + 1 + 2 ≤ Δ := by exact_mod_cast (by omega : a + 1 + 2 ≤ Δ)
  have hden : 0 < (((Δ : ℝ) - a + 1) * ((a : ℝ) + 1)) *
      (((Δ : ℝ) - (a + 1) + 1) * ((a : ℝ) + 2)) := by
    apply mul_pos <;> apply mul_pos <;> first | positivity | linarith
  have hdiff := adjacent_difference Δ a ha
  rw [qpoly_factor Δ hΔ] at hdiff
  have hf : 0 ≤ (a : ℝ) + root Δ + 2 * Δ - 1 := by
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
    linarith [hr.1]
  constructor
  · intro haopt
    have halow : (a : ℝ) < root Δ := Nat.lt_ceil.mp haopt
    have hp : (a - root Δ) * ((a : ℝ) + root Δ + 2 * Δ - 1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hf
    have he := div_nonneg (neg_nonneg.mpr hp) hden.le
    linarith
  · intro haopt
    have hceil : root Δ ≤ (optimalParameter Δ : ℝ) := Nat.le_ceil _
    have hao : (optimalParameter Δ : ℝ) ≤ a := by exact_mod_cast haopt
    have hp : 0 ≤ (a - root Δ) * ((a : ℝ) + root Δ + 2 * Δ - 1) :=
      mul_nonneg (by linarith) hf
    have he := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) hden.le
    linarith

theorem optimalParameter_maximizes (Δ : ℕ) (hΔ : 4 ≤ Δ) :
    ∀ b ∈ Icc 1 (Δ - 2), candidate Δ b ≤ candidate Δ (optimalParameter Δ) := by
  intro b hb
  have ho := mem_Icc.mp (optimalParameter_bounds Δ hΔ)
  have hb' := mem_Icc.mp hb
  by_cases hbo : b ≤ optimalParameter Δ
  · have hi : ∀ m, b ≤ m → m ≤ optimalParameter Δ → candidate Δ b ≤ candidate Δ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ m hm ih =>
        intro hmo
        exact (ih (by omega)).trans
          ((adjacent_sign Δ m hΔ (by omega)).1 (by omega))
    exact hi _ hbo le_rfl
  · have hob : optimalParameter Δ ≤ b := by omega
    have hi : ∀ m, optimalParameter Δ ≤ m → m ≤ Δ - 2 →
        candidate Δ m ≤ candidate Δ (optimalParameter Δ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ m hm ih =>
        intro hmΔ
        exact ((adjacent_sign Δ m hΔ (by omega)).2 hm).trans (ih (by omega))
    exact hi b hob hb'.2

theorem constant_closed_form (Δ : ℕ) (hΔ : 4 ≤ Δ) :
    constant Δ = candidate Δ (optimalParameter Δ) := by
  obtain ⟨a, ha, he⟩ := exists_optimal Δ hΔ
  apply le_antisymm
  · rw [← he]
    exact optimalParameter_maximizes Δ hΔ a ha
  · exact candidate_le_constant Δ _ (optimalParameter_bounds Δ hΔ)

theorem main_closed_form (Δ : ℕ) (hΔ : 4 ≤ Δ) :
    cForest Δ = candidate Δ (optimalParameter Δ) ∧
      cBip Δ = candidate Δ (optimalParameter Δ) := by
  have h := main_exact_constant Δ hΔ
  rw [constant_closed_form Δ hΔ] at h
  exact h

end ForestBipartite
