import DirectionA.Parameters

namespace DirectionA
open Finset ForestBipartite DominationTransfer

private theorem difference_signs (Δ k a : ℕ) (hΔ : 2 * k + 4 ≤ Δ)
    (ha : a + 1 ≤ Δ - k - 1) :
    (candidate Δ k a < candidate Δ k (a + 1) ↔ (a : ℝ) < root Δ k) ∧
    (candidate Δ k a = candidate Δ k (a + 1) ↔ (a : ℝ) = root Δ k) := by
  have hd : (2 : ℝ) * k + 4 ≤ Δ := by exact_mod_cast hΔ
  have had : (a : ℝ) + k + 2 ≤ Δ := by exact_mod_cast (by omega : a + k + 2 ≤ Δ)
  have hr := root_properties Δ k hΔ
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hf : 0 < (k : ℝ) * (a + root Δ k) + 2 * Δ - k := by
    have hp := mul_nonneg hk (by linarith : 0 ≤ (a : ℝ) + root Δ k)
    linarith
  have hden : 0 < (((Δ : ℝ) - a + 1) * ((a : ℝ) + 1)) *
      (((Δ : ℝ) - (a + 1) + 1) * ((a : ℝ) + 2)) := by
    apply mul_pos <;> apply mul_pos <;> first | positivity | linarith
  have he := adjacent_difference Δ k a ha
  rw [qpoly_factor Δ k hΔ] at he
  have hcross := (div_eq_iff hden.ne').mp he.symm
  constructor
  · constructor
    · intro hlt
      have hp := mul_pos (sub_pos.mpr hlt) hden
      have hn : (a : ℝ) - root Δ k < 0 := by nlinarith
      linarith
    · intro hlt
      have hp := mul_neg_of_neg_of_pos (by linarith : (a : ℝ) - root Δ k < 0) hf
      have hn : 0 < candidate Δ k (a + 1) - candidate Δ k a := by nlinarith
      linarith
  · constructor
    · intro heq
      rw [heq] at hcross
      have hn : (a : ℝ) - root Δ k = 0 := by nlinarith
      linarith
    · intro heq
      rw [heq] at he
      simp only [sub_self, zero_mul, neg_zero, zero_div] at he
      linarith

/-- All optimal integers, including the exact integer-root tie condition.
This does not replace an integrality check by a square-discriminant check. -/
theorem all_optimal_parameters (Δ k a : ℕ) (hΔ : 2 * k + 4 ≤ Δ) :
    a ∈ optimalParameters Δ k ↔
      a = optimalParameter Δ k ∨
        (a = optimalParameter Δ k + 1 ∧ (optimalParameter Δ k : ℝ) = root Δ k) := by
  have ho := mem_Icc.mp (optimalParameter_bounds Δ k hΔ)
  have hr := root_properties Δ k hΔ
  have hceil : root Δ k ≤ (optimalParameter Δ k : ℝ) := Nat.le_ceil _
  constructor
  · intro ha
    obtain ⟨haI, heq⟩ := (mem_optimalParameters _ _ _).mp ha
    have hab := mem_Icc.mp haI
    have hlow : optimalParameter Δ k ≤ a := by
      by_contra hn
      have hlt : a < optimalParameter Δ k := by omega
      have hstrict := (difference_signs Δ k a hΔ (by omega)).1.mpr (Nat.lt_ceil.mp hlt)
      have hc := candidate_le_constant Δ k (a + 1) (mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [heq] at hstrict
      linarith
    by_cases hea : a = optimalParameter Δ k
    · exact Or.inl hea
    · have hprev : optimalParameter Δ k ≤ a - 1 := by omega
      have hprevI : a - 1 ∈ Icc 1 (Δ - k - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
      have hnext : a - 1 + 1 = a := by omega
      have hdesc := (adjacent_sign Δ k (a - 1) hΔ (by omega)).2 hprev
      have hupper := candidate_le_constant Δ k (a - 1) hprevI
      have htie : candidate Δ k (a - 1) = candidate Δ k (a - 1 + 1) := by
        rw [hnext] at hdesc ⊢
        rw [heq] at hdesc ⊢
        exact le_antisymm hupper hdesc
      have hroot := (difference_signs Δ k (a - 1) hΔ (by omega)).2.mp htie
      have hpn : (optimalParameter Δ k : ℝ) ≤ (a - 1 : ℕ) := by exact_mod_cast hprev
      have hp : a - 1 = optimalParameter Δ k := by
        exact_mod_cast (show ((a - 1 : ℕ) : ℝ) = optimalParameter Δ k from by linarith)
      exact Or.inr ⟨by omega, hp ▸ hroot⟩
  · rintro (rfl | ⟨rfl, hroot⟩)
    · exact (mem_optimalParameters _ _ _).mpr
        ⟨optimalParameter_bounds Δ k hΔ, (constant_closed_form Δ k hΔ).symm⟩
    · have hupper : optimalParameter Δ k + 1 ≤ Δ - k - 1 := by
        have hcast : ((Δ - k - 1 : ℕ) : ℝ) = (Δ : ℝ) - k - 1 := by
          rw [Nat.sub_sub, Nat.cast_sub (by omega : k + 1 ≤ Δ)]
          push_cast
          ring
        have hh : (optimalParameter Δ k : ℝ) < (Δ - k - 1 : ℕ) := by
          rw [hroot, hcast]
          exact hr.2.1
        have hn : optimalParameter Δ k < Δ - k - 1 := by exact_mod_cast hh
        omega
      have htie := (difference_signs Δ k (optimalParameter Δ k) hΔ hupper).2.mpr hroot
      exact (mem_optimalParameters _ _ _).mpr
        ⟨mem_Icc.mpr ⟨by omega, hupper⟩, htie.symm.trans (constant_closed_form Δ k hΔ).symm⟩

theorem optimal_parameters_within_one (Δ k a b : ℕ) (hΔ : 2 * k + 4 ≤ Δ)
    (ha : a ∈ optimalParameters Δ k) (hb : b ∈ optimalParameters Δ k) :
    a ≤ b + 1 ∧ b ≤ a + 1 := by
  have h₁ := (all_optimal_parameters Δ k a hΔ).mp ha
  have h₂ := (all_optimal_parameters Δ k b hΔ).mp hb
  rcases h₁ with h₁ | ⟨h₁, _⟩ <;> rcases h₂ with h₂ | ⟨h₂, _⟩ <;> omega

end DirectionA
