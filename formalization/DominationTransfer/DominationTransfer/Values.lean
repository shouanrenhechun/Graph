import DominationTransfer.Optimization
import Mathlib.Tactic.IntervalCases

namespace DominationTransfer
open Finset ForestBipartite

theorem constant_eq_of_candidates (Δ k : ℕ) (C : ℝ)
    (hlower : C ≤ constant Δ k) (hhalf : (1 : ℝ) / 2 ≤ C)
    (hupper : ∀ a ∈ Icc 1 (Δ - k - 1), candidate Δ k a ≤ C) : constant Δ k = C := by
  classical
  apply le_antisymm _ hlower
  apply Finset.max'_le
  intro x hx
  rcases mem_insert.mp hx with rfl | hx
  · exact hhalf
  · obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
    exact hupper a ha

/-! All twenty entries of the paper's table are proved for the actual
supremum constants. They are consequences of the general theorem, not its input. -/

theorem table_delta4_k0 : cDegenerate 4 0 = (5 : ℝ) / 9 := by
  rw [main_exact_constant 4 0 (by norm_num)]
  apply constant_eq_of_candidates
  · have hh := candidate_le_constant 4 0 2 (by norm_num)
    norm_num [candidate] at hh
    exact hh
  · norm_num
  · intro a ha
    have hlo : 1 ≤ a := (mem_Icc.mp ha).1
    have hhi : a ≤ 3 := by have hh := (mem_Icc.mp ha).2; omega
    interval_cases a <;> norm_num [candidate]

theorem table_delta4_k1 : cDegenerate 4 1 = (1 : ℝ) / 2 := by
  rw [main_exact_constant 4 1 (by norm_num)]
  apply constant_eq_of_candidates
  · exact half_le_constant 4 1
  · norm_num
  · intro a ha
    have hlo : 1 ≤ a := (mem_Icc.mp ha).1
    have hhi : a ≤ 2 := by have hh := (mem_Icc.mp ha).2; omega
    interval_cases a <;> norm_num [candidate]

theorem table_delta4_k2 : cDegenerate 4 2 = (1 : ℝ) / 2 := by
  rw [main_exact_constant 4 2 (by norm_num)]
  apply constant_eq_of_candidates
  · exact half_le_constant 4 2
  · norm_num
  · intro a ha
    have hlo : 1 ≤ a := (mem_Icc.mp ha).1
    have hhi : a ≤ 1 := by have hh := (mem_Icc.mp ha).2; omega
    interval_cases a <;> norm_num [candidate]

theorem table_delta4_k3 : cDegenerate 4 3 = (1 : ℝ) / 2 := by
  rw [main_exact_constant 4 3 (by norm_num)]
  apply constant_eq_of_candidates
  · exact half_le_constant 4 3
  · norm_num
  · intro a ha
    have hlo : 1 ≤ a := (mem_Icc.mp ha).1
    have hhi : a ≤ 0 := by have hh := (mem_Icc.mp ha).2; omega
    omega

theorem table_delta6_k0 : cDegenerate 6 0 = (5 : ℝ) / 8 := by
  rw [main_exact_constant 6 0 (by norm_num)]
  apply constant_eq_of_candidates
  · have hh := candidate_le_constant 6 0 3 (by norm_num)
    norm_num [candidate] at hh
    exact hh
  · norm_num
  · intro a ha
    have hlo : 1 ≤ a := (mem_Icc.mp ha).1
    have hhi : a ≤ 5 := by have hh := (mem_Icc.mp ha).2; omega
    interval_cases a <;> norm_num [candidate]

theorem table_delta6_k1 : cDegenerate 6 1 = (8 : ℝ) / 15 := by
  rw [main_exact_constant 6 1 (by norm_num)]
  apply constant_eq_of_candidates
  · have hh := candidate_le_constant 6 1 2 (by norm_num)
    norm_num [candidate] at hh
    exact hh
  · norm_num
  · intro a ha
    have hlo : 1 ≤ a := (mem_Icc.mp ha).1
    have hhi : a ≤ 4 := by have hh := (mem_Icc.mp ha).2; omega
    interval_cases a <;> norm_num [candidate]

theorem table_delta6_k2 : cDegenerate 6 2 = (1 : ℝ) / 2 := by
  rw [main_exact_constant 6 2 (by norm_num)]
  apply constant_eq_of_candidates
  · exact half_le_constant 6 2
  · norm_num
  · intro a ha
    have hlo : 1 ≤ a := (mem_Icc.mp ha).1
    have hhi : a ≤ 3 := by have hh := (mem_Icc.mp ha).2; omega
    interval_cases a <;> norm_num [candidate]

theorem table_delta6_k3 : cDegenerate 6 3 = (1 : ℝ) / 2 := by
  rw [main_exact_constant 6 3 (by norm_num)]
  apply constant_eq_of_candidates
  · exact half_le_constant 6 3
  · norm_num
  · intro a ha
    have hlo : 1 ≤ a := (mem_Icc.mp ha).1
    have hhi : a ≤ 2 := by have hh := (mem_Icc.mp ha).2; omega
    interval_cases a <;> norm_num [candidate]

theorem table_delta8_k0 : cDegenerate 8 0 = (17 : ℝ) / 25 := by
  rw [main_exact_constant 8 0 (by norm_num)]
  apply constant_eq_of_candidates
  · have hh := candidate_le_constant 8 0 4 (by norm_num)
    norm_num [candidate] at hh
    exact hh
  · norm_num
  · intro a ha
    have hlo : 1 ≤ a := (mem_Icc.mp ha).1
    have hhi : a ≤ 7 := by have hh := (mem_Icc.mp ha).2; omega
    interval_cases a <;> norm_num [candidate]

theorem table_delta8_k1 : cDegenerate 8 1 = (7 : ℝ) / 12 := by
  rw [main_exact_constant 8 1 (by norm_num)]
  apply constant_eq_of_candidates
  · have hh := candidate_le_constant 8 1 3 (by norm_num)
    norm_num [candidate] at hh
    exact hh
  · norm_num
  · intro a ha
    have hlo : 1 ≤ a := (mem_Icc.mp ha).1
    have hhi : a ≤ 6 := by have hh := (mem_Icc.mp ha).2; omega
    interval_cases a <;> norm_num [candidate]

theorem table_delta8_k2 : cDegenerate 8 2 = (11 : ℝ) / 21 := by
  rw [main_exact_constant 8 2 (by norm_num)]
  apply constant_eq_of_candidates
  · have hh := candidate_le_constant 8 2 2 (by norm_num)
    norm_num [candidate] at hh
    exact hh
  · norm_num
  · intro a ha
    have hlo : 1 ≤ a := (mem_Icc.mp ha).1
    have hhi : a ≤ 5 := by have hh := (mem_Icc.mp ha).2; omega
    interval_cases a <;> norm_num [candidate]

theorem table_delta8_k3 : cDegenerate 8 3 = (1 : ℝ) / 2 := by
  rw [main_exact_constant 8 3 (by norm_num)]
  apply constant_eq_of_candidates
  · exact half_le_constant 8 3
  · norm_num
  · intro a ha
    have hlo : 1 ≤ a := (mem_Icc.mp ha).1
    have hhi : a ≤ 4 := by have hh := (mem_Icc.mp ha).2; omega
    interval_cases a <;> norm_num [candidate]

theorem table_delta10_k0 : cDegenerate 10 0 = (13 : ℝ) / 18 := by
  rw [main_exact_constant 10 0 (by norm_num)]
  apply constant_eq_of_candidates
  · have hh := candidate_le_constant 10 0 5 (by norm_num)
    norm_num [candidate] at hh
    exact hh
  · norm_num
  · intro a ha
    have hlo : 1 ≤ a := (mem_Icc.mp ha).1
    have hhi : a ≤ 9 := by have hh := (mem_Icc.mp ha).2; omega
    interval_cases a <;> norm_num [candidate]

theorem table_delta10_k1 : cDegenerate 10 1 = (22 : ℝ) / 35 := by
  rw [main_exact_constant 10 1 (by norm_num)]
  apply constant_eq_of_candidates
  · have hh := candidate_le_constant 10 1 4 (by norm_num)
    norm_num [candidate] at hh
    exact hh
  · norm_num
  · intro a ha
    have hlo : 1 ≤ a := (mem_Icc.mp ha).1
    have hhi : a ≤ 8 := by have hh := (mem_Icc.mp ha).2; omega
    interval_cases a <;> norm_num [candidate]

theorem table_delta10_k2 : cDegenerate 10 2 = (9 : ℝ) / 16 := by
  rw [main_exact_constant 10 2 (by norm_num)]
  apply constant_eq_of_candidates
  · have hh := candidate_le_constant 10 2 3 (by norm_num)
    norm_num [candidate] at hh
    exact hh
  · norm_num
  · intro a ha
    have hlo : 1 ≤ a := (mem_Icc.mp ha).1
    have hhi : a ≤ 7 := by have hh := (mem_Icc.mp ha).2; omega
    interval_cases a <;> norm_num [candidate]

theorem table_delta10_k3 : cDegenerate 10 3 = (14 : ℝ) / 27 := by
  rw [main_exact_constant 10 3 (by norm_num)]
  apply constant_eq_of_candidates
  · have hh := candidate_le_constant 10 3 2 (by norm_num)
    norm_num [candidate] at hh
    exact hh
  · norm_num
  · intro a ha
    have hlo : 1 ≤ a := (mem_Icc.mp ha).1
    have hhi : a ≤ 6 := by have hh := (mem_Icc.mp ha).2; omega
    interval_cases a <;> norm_num [candidate]

theorem table_delta12_k0 : cDegenerate 12 0 = (37 : ℝ) / 49 := by
  rw [main_exact_constant 12 0 (by norm_num)]
  apply constant_eq_of_candidates
  · have hh := candidate_le_constant 12 0 6 (by norm_num)
    norm_num [candidate] at hh
    exact hh
  · norm_num
  · intro a ha
    have hlo : 1 ≤ a := (mem_Icc.mp ha).1
    have hhi : a ≤ 11 := by have hh := (mem_Icc.mp ha).2; omega
    interval_cases a <;> norm_num [candidate]

theorem table_delta12_k1 : cDegenerate 12 1 = (2 : ℝ) / 3 := by
  rw [main_exact_constant 12 1 (by norm_num)]
  apply constant_eq_of_candidates
  · have hh := candidate_le_constant 12 1 4 (by norm_num)
    norm_num [candidate] at hh
    exact hh
  · norm_num
  · intro a ha
    have hlo : 1 ≤ a := (mem_Icc.mp ha).1
    have hhi : a ≤ 10 := by have hh := (mem_Icc.mp ha).2; omega
    interval_cases a <;> norm_num [candidate]

theorem table_delta12_k2 : cDegenerate 12 2 = (3 : ℝ) / 5 := by
  rw [main_exact_constant 12 2 (by norm_num)]
  apply constant_eq_of_candidates
  · have hh := candidate_le_constant 12 2 3 (by norm_num)
    norm_num [candidate] at hh
    exact hh
  · norm_num
  · intro a ha
    have hlo : 1 ≤ a := (mem_Icc.mp ha).1
    have hhi : a ≤ 9 := by have hh := (mem_Icc.mp ha).2; omega
    interval_cases a <;> norm_num [candidate]

theorem table_delta12_k3 : cDegenerate 12 3 = (11 : ℝ) / 20 := by
  rw [main_exact_constant 12 3 (by norm_num)]
  apply constant_eq_of_candidates
  · have hh := candidate_le_constant 12 3 3 (by norm_num)
    norm_num [candidate] at hh
    exact hh
  · norm_num
  · intro a ha
    have hlo : 1 ≤ a := (mem_Icc.mp ha).1
    have hhi : a ≤ 8 := by have hh := (mem_Icc.mp ha).2; omega
    interval_cases a <;> norm_num [candidate]

end DominationTransfer
