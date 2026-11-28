import DominationTransfer.Main

namespace DominationTransfer
open Finset ForestBipartite
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem allocation_balance {G : SimpleGraph V} (K : Allocation G) : K.C.card ≤ K.Q.card := by
  have hh : (∑ _v ∈ K.C, 1) ≤ ∑ v ∈ K.C, (K.part v).card := by
    apply sum_le_sum
    intro v hv
    exact card_pos.mpr (K.part_nonempty v hv)
  simpa only [sum_const, smul_eq_mul, mul_one, K.sum_parts] using hh

theorem allocation_total_degree {G : SimpleGraph V} (K : Allocation G) (Δ : ℕ)
    (hΔ : MaxDegreeLE G Δ) : Fintype.card V ≤ (Δ + 1) * K.C.card := by
  rw [K.vertex_count]
  calc
    (∑ v ∈ K.C, ((K.part v).card + 1)) ≤ ∑ _v ∈ K.C, (Δ + 1) := by
      apply sum_le_sum
      intro v hv
      have hh := K.local_degree_bound Δ hΔ v hv
      omega
    _ = _ := by simp [mul_comm]

/-- The core form of paper Corollary 9.1. The selection input is an explicit
weighted beta inequality, not an unproved sparse graph assertion. -/
theorem sparse_transfer {G : SimpleGraph V} (K : Allocation G)
    (P : Finset V → Prop) (hP : ClosedUnderIsolated G P) (ρ : ℝ)
    (hselect : ρ * (∑ v ∈ K.C, ((K.part v).card - (1 : ℝ))) ≤
      beta K.C P hP.1 (fun v => (K.part v).card - (1 : ℝ))) :
    ∃ D : Finset V, Dominates G D ∧ P D ∧
      (D.card : ℝ) ≤ (1 - ρ) * K.Q.card + ρ * K.C.card := by
  obtain ⟨D, hD, hPD, hcard⟩ := transfer_beta K P hP
  have hsum : (∑ v ∈ K.C, ((K.part v).card - (1 : ℝ))) =
      (K.Q.card : ℝ) - K.C.card := by
    rw [sum_sub_distrib]
    have hQ : (∑ v ∈ K.C, ((K.part v).card : ℝ)) = K.Q.card := by
      exact_mod_cast K.sum_parts
    simp only [hQ, sum_const, nsmul_eq_mul, mul_one]
  rw [hsum] at hselect
  exact ⟨D, hD, hPD, by nlinarith⟩

theorem sparse_half_bound {G : SimpleGraph V} (K : Allocation G)
    (P : Finset V → Prop) (hP : ClosedUnderIsolated G P) (ρ : ℝ) (hρ : 1 / 2 ≤ ρ)
    (hselect : ρ * (∑ v ∈ K.C, ((K.part v).card - (1 : ℝ))) ≤
      beta K.C P hP.1 (fun v => (K.part v).card - (1 : ℝ))) :
    ∃ D : Finset V, Dominates G D ∧ P D ∧ (D.card : ℝ) ≤ Fintype.card V / 2 := by
  obtain ⟨D, hD, hPD, hcard⟩ := sparse_transfer K P hP ρ hselect
  have hbal : (K.C.card : ℝ) ≤ K.Q.card := by exact_mod_cast allocation_balance K
  have hn : (K.C.card : ℝ) + K.Q.card = Fintype.card V := by
    have hh : K.C.card + K.Q.card = Fintype.card V := by
      rw [← card_union_of_disjoint K.disjoint, K.union_eq, card_univ]
    exact_mod_cast hh
  have hp := mul_nonneg (by linarith : 0 ≤ ρ - 1 / 2) (by linarith : 0 ≤ (K.Q.card : ℝ) - K.C.card)
  exact ⟨D, hD, hPD, by nlinarith⟩

theorem sparse_degree_bound {G : SimpleGraph V} (K : Allocation G) (Δ : ℕ)
    (hΔ : MaxDegreeLE G Δ) (P : Finset V → Prop) (hP : ClosedUnderIsolated G P)
    (ρ : ℝ) (hρ : ρ ≤ 1 / 2)
    (hselect : ρ * (∑ v ∈ K.C, ((K.part v).card - (1 : ℝ))) ≤
      beta K.C P hP.1 (fun v => (K.part v).card - (1 : ℝ))) :
    ∃ D : Finset V, Dominates G D ∧ P D ∧
      (D.card : ℝ) ≤ (1 - ρ - (1 - 2 * ρ) / (Δ + 1)) * Fintype.card V := by
  obtain ⟨D, hD, hPD, hcard⟩ := sparse_transfer K P hP ρ hselect
  have htot : (Fintype.card V : ℝ) ≤ ((Δ : ℝ) + 1) * K.C.card := by
    exact_mod_cast allocation_total_degree K Δ hΔ
  have hn : (K.C.card : ℝ) + K.Q.card = Fintype.card V := by
    have hh : K.C.card + K.Q.card = Fintype.card V := by
      rw [← card_union_of_disjoint K.disjoint, K.union_eq, card_univ]
    exact_mod_cast hh
  have hd : 0 < (Δ : ℝ) + 1 := by positivity
  have hClower : (Fintype.card V : ℝ) / (Δ + 1) ≤ K.C.card :=
    (div_le_iff₀ hd).mpr (by simpa only [mul_comm] using htot)
  have hp := mul_nonneg (by linarith : 0 ≤ 1 - 2 * ρ)
    (by linarith : 0 ≤ (K.C.card : ℝ) - Fintype.card V / (Δ + 1))
  have hid : (1 - ρ - (1 - 2 * ρ) / (Δ + 1)) * Fintype.card V =
      (1 - ρ) * Fintype.card V - (1 - 2 * ρ) * (Fintype.card V / (Δ + 1)) := by ring
  refine ⟨D, hD, hPD, ?_⟩
  rw [hid]
  nlinarith

end DominationTransfer
