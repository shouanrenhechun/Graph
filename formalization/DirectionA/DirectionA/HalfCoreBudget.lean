import DirectionA.LeastEdgeAllocation

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def halfDeficit (G : SimpleGraph V) (k : ℕ) : ℝ :=
  (Fintype.card V : ℝ) / 2 - gammaK G k

theorem deficit_eq_half {G : SimpleGraph V} (Δ k : ℕ) (hhalf : Δ ≤ 2 * k + 3) :
    deficit G Δ k = halfDeficit G k := by
  rw [deficit, (half_threshold Δ k).mpr hhalf]
  unfold halfDeficit
  ring

theorem localLoss_half_factor (Δ k a d : ℕ) (hhalf : Δ ≤ 2 * k + 3) :
    localLoss Δ k a d = ((a : ℝ) - 1) * (selectionProbability k d - 1 / 2) := by
  rw [localLoss, (half_threshold Δ k).mpr hhalf]
  ring

/-- Paper A4.H.4: all zero-loss local types in the half range. -/
theorem half_localLoss_zero_iff (Δ k a d : ℕ) (hhalf : Δ ≤ 2 * k + 3)
    (ha : 1 ≤ a) (hd : d + a ≤ Δ) :
    localLoss Δ k a d = 0 ↔ a = 1 ∨ (a = 2 ∧ d = 2 * k + 1 ∧ Δ = 2 * k + 3) := by
  constructor
  · intro hz
    by_cases ha1 : a = 1
    · exact Or.inl ha1
    have ha2 : 2 ≤ a := by omega
    have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha2
    rw [localLoss_half_factor Δ k a d hhalf] at hz
    have hp : selectionProbability k d = (1 : ℝ) / 2 := by
      have hh := (mul_eq_zero.mp hz).resolve_left (by linarith : (a : ℝ) - 1 ≠ 0)
      linarith
    by_cases hdk : d ≤ k
    · rw [probability_small k d hdk] at hp
      norm_num at hp
    · rw [probability_large k d (by omega)] at hp
      have hh := (div_eq_iff (by positivity : (d : ℝ) + 1 ≠ 0)).mp hp
      have hdR : (d : ℝ) = 2 * k + 1 := by linarith
      have hde : d = 2 * k + 1 := by exact_mod_cast hdR
      exact Or.inr ⟨by omega, hde, by omega⟩
  · rintro (ha1 | ⟨ha2, hd2, _⟩)
    · rw [localLoss_half_factor Δ k a d hhalf, ha1]
      norm_num
    · subst a
      subst d
      rw [localLoss_half_factor Δ k 2 (2 * k + 1) hhalf, probability_large k (2 * k + 1) (by omega)]
      push_cast
      field_simp
      <;> ring

theorem noncritical_localLoss_zero_iff (Δ k a d : ℕ) (hhalf : Δ ≤ 2 * k + 2)
    (ha : 1 ≤ a) (hd : d + a ≤ Δ) : localLoss Δ k a d = 0 ↔ a = 1 := by
  rw [half_localLoss_zero_iff Δ k a d (by omega) ha hd]
  constructor
  · rintro (h | ⟨_, _, h⟩)
    · exact h
    · omega
  · exact Or.inl

theorem half_allocation_budget {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hhalf : Δ ≤ 2 * k + 3) :
    (∑ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v)) + selectionGap K k ≤ halfDeficit G k := by
  simpa only [deficit_eq_half Δ k hhalf] using allocation_budget K Δ k

theorem half_equality_core_types {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hhalf : Δ ≤ 2 * k + 3) (hΔ : MaxDegreeLE G Δ)
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ) / 2) :
    ∀ v ∈ K.C, (K.part v).card = 1 ∨
      ((K.part v).card = 2 ∧ degreeIn G K.C v = 2 * k + 1 ∧ Δ = 2 * k + 3) := by
  have hz : deficit G Δ k = 0 := by rw [deficit_eq_half Δ k hhalf, halfDeficit, heq]; ring
  have hl := (equality_budget_rigidity K Δ k hΔ hz).2
  intro v hv
  exact (half_localLoss_zero_iff Δ k _ _ hhalf (card_pos.mpr (K.part_nonempty v hv))
    (K.local_degree_bound Δ hΔ v hv)).mp (hl v hv)

theorem half_least_edge_core_types {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (Δ k : ℕ) (hhalf : Δ ≤ 2 * k + 3) (hΔ : MaxDegreeLE G Δ)
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ) / 2) :
    ∀ v ∈ K.C, ((K.part v).card = 1 ∧ degreeIn G K.C v = 0) ∨
      ((K.part v).card = 2 ∧ degreeIn G K.C v = 2 * k + 1 ∧ Δ = 2 * k + 3) := by
  intro v hv
  rcases half_equality_core_types K Δ k hhalf hΔ heq v hv with ha | ha
  · exact Or.inl ⟨ha, least_edge_allocation_one_part_isolated K hK hv ha⟩
  · exact Or.inr ha

theorem half_noncritical_core_rigidity {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (Δ k : ℕ) (hhalf : Δ ≤ 2 * k + 2) (hΔ : MaxDegreeLE G Δ)
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ) / 2) :
    ∀ v ∈ K.C, (K.part v).card = 1 ∧ degreeIn G K.C v = 0 := by
  intro v hv
  rcases half_least_edge_core_types K hK Δ k (by omega) hΔ heq v hv with ha | ⟨_, _, hc⟩
  · exact ha
  · omega

/-- In the noncritical half-equality range, ordinary domination itself
attains half order. This is the necessary input for its structural classification. -/
theorem half_noncritical_ordinary_minimum {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (Δ k : ℕ) (hhalf : Δ ≤ 2 * k + 2) (hΔ : MaxDegreeLE G Δ)
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ) / 2) :
    Fintype.card V = 2 * K.C.card ∧ ∀ D : Finset V, Dominates G D → Fintype.card V ≤ 2 * D.card := by
  have ht := half_noncritical_core_rigidity K hK Δ k hhalf hΔ heq
  have hn : Fintype.card V = 2 * K.C.card := by
    have hv := K.vertex_count
    have hs : (∑ v ∈ K.C, ((K.part v).card + 1)) = ∑ _v ∈ K.C, (2 : ℕ) := by
      apply sum_congr rfl
      intro v hv
      rw [(ht v hv).1]
    rw [hs] at hv
    simpa [Nat.mul_comm] using hv
  refine ⟨hn, ?_⟩
  intro D hD
  rw [hn]
  exact Nat.mul_le_mul_left 2 (hK.1.2 D hD)

end DirectionA
