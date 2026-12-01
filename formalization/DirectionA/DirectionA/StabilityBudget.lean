import DirectionA.Budget

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def positiveLosses (Δ k : ℕ) : Finset ℝ := by
  classical
  let pairs := ((Icc 1 Δ) ×ˢ (range (Δ + 1))).filter
    (fun p : ℕ × ℕ => p.2 + p.1 ≤ Δ)
  exact (pairs.image (fun p => localLoss Δ k p.1 p.2)).filter (0 < ·)

theorem positiveLosses_nonempty (Δ k : ℕ) (hΔ : 2 * k + 4 ≤ Δ) :
    (positiveLosses Δ k).Nonempty := by
  classical
  have hz : localLoss Δ k 1 0 = 2 * constant Δ k - 1 := by simp [localLoss]; ring
  have hp : 0 < localLoss Δ k 1 0 := by rw [hz]; linarith [constant_gt_half Δ k hΔ]
  refine ⟨localLoss Δ k 1 0, mem_filter.mpr ⟨?_, hp⟩⟩
  apply mem_image.mpr
  refine ⟨(1, 0), mem_filter.mpr ⟨?_, by omega⟩, rfl⟩
  simp only [mem_product, mem_Icc, mem_range]
  omega

noncomputable def lossGap (Δ k : ℕ) (hΔ : 2 * k + 4 ≤ Δ) : ℝ := by
  classical exact (positiveLosses Δ k).min' (positiveLosses_nonempty Δ k hΔ)

theorem lossGap_pos (Δ k : ℕ) (hΔ : 2 * k + 4 ≤ Δ) : 0 < lossGap Δ k hΔ := by
  classical
  exact (mem_filter.mp ((positiveLosses Δ k).min'_mem (positiveLosses_nonempty Δ k hΔ))).2

theorem lossGap_le (Δ k a d : ℕ) (hΔ : 2 * k + 4 ≤ Δ)
    (ha : 1 ≤ a) (hd : d + a ≤ Δ) (hp : 0 < localLoss Δ k a d) :
    lossGap Δ k hΔ ≤ localLoss Δ k a d := by
  classical
  apply Finset.min'_le
  apply mem_filter.mpr
  refine ⟨mem_image.mpr ⟨(a, d), mem_filter.mpr ⟨?_, hd⟩, rfl⟩, hp⟩
  simp only [mem_product, mem_Icc, mem_range]
  omega

noncomputable def badCores {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) : Finset V := by
  classical exact K.C.filter fun v => ¬ ((K.part v).card ∈ optimalParameters Δ k ∧
    degreeIn G K.C v + (K.part v).card = Δ)

/-- Quantitative bound on actual bad cores, valid for every allocation of G.
The finite gap is proved positive, not postulated. -/
theorem bad_core_bound {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ) :
    lossGap Δ k hlarge * (badCores K Δ k).card ≤ deficit G Δ k := by
  classical
  have hnonneg : ∀ v ∈ K.C, 0 ≤ localLoss Δ k (K.part v).card (degreeIn G K.C v) := by
    intro v hv
    exact localLoss_nonneg Δ k _ _ (card_pos.mpr (K.part_nonempty v hv))
      (K.local_degree_bound Δ hΔ v hv)
  have hpoint : ∀ v ∈ badCores K Δ k,
      lossGap Δ k hlarge ≤ localLoss Δ k (K.part v).card (degreeIn G K.C v) := by
    intro v hv
    obtain ⟨hvC, hbad⟩ := mem_filter.mp hv
    have ha := card_pos.mpr (K.part_nonempty v hvC)
    have hd := K.local_degree_bound Δ hΔ v hvC
    have hn : localLoss Δ k (K.part v).card (degreeIn G K.C v) ≠ 0 :=
      fun hz => hbad ((localLoss_eq_zero_iff Δ k _ _ hlarge ha hd).mp hz)
    exact lossGap_le Δ k _ _ hlarge ha hd (lt_of_le_of_ne (hnonneg v hvC) (Ne.symm hn))
  have hsum := sum_le_sum hpoint
  have hsub := sum_le_sum_of_subset_of_nonneg
    (show badCores K Δ k ⊆ K.C from filter_subset _ K.C)
    (fun v hv _ => hnonneg v hv)
  change (∑ v ∈ badCores K Δ k, localLoss Δ k (K.part v).card (degreeIn G K.C v)) ≤
    ∑ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v) at hsub
  have hbudget := allocation_budget K Δ k
  have hgap := selectionGap_nonneg K k
  simp only [sum_const, nsmul_eq_mul] at hsum
  nlinarith

noncomputable def badCoreDeletion {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) : Finset V :=
  badCores K Δ k ∪ (badCores K Δ k).biUnion K.part

theorem badCoreDeletion_card {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hΔ : MaxDegreeLE G Δ) :
    (badCoreDeletion K Δ k).card ≤ (Δ + 1) * (badCores K Δ k).card := by
  classical
  have hparts : ∀ v ∈ badCores K Δ k, (K.part v).card ≤ Δ := by
    intro v hv
    have hh := K.local_degree_bound Δ hΔ v (mem_filter.mp hv).1
    omega
  have hs : (∑ v ∈ badCores K Δ k, (K.part v).card) ≤ (badCores K Δ k).card * Δ := by
    have hh := sum_le_sum hparts
    simpa using hh
  have hu := card_union_le (badCores K Δ k) ((badCores K Δ k).biUnion K.part)
  have hb := card_biUnion_le (s := badCores K Δ k) (t := K.part)
  unfold badCoreDeletion
  nlinarith

theorem bad_core_deletion_bound {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ) :
    ((badCoreDeletion K Δ k).card : ℝ) ≤
      ((Δ : ℝ) + 1) / lossGap Δ k hlarge * deficit G Δ k := by
  have hc : ((badCoreDeletion K Δ k).card : ℝ) ≤
      ((Δ : ℝ) + 1) * (badCores K Δ k).card := by
    exact_mod_cast badCoreDeletion_card K Δ k hΔ
  have hb := bad_core_bound K Δ k hlarge hΔ
  have hp := lossGap_pos Δ k hlarge
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hp).mpr
  calc
    ((badCoreDeletion K Δ k).card : ℝ) * lossGap Δ k hlarge ≤
        (((Δ : ℝ) + 1) * (badCores K Δ k).card) * lossGap Δ k hlarge :=
      mul_le_mul_of_nonneg_right hc hp.le
    _ = ((Δ : ℝ) + 1) * (lossGap Δ k hlarge * (badCores K Δ k).card) := by ring
    _ ≤ ((Δ : ℝ) + 1) * deficit G Δ k :=
      mul_le_mul_of_nonneg_left hb (by positivity)

/-- The common-budget arithmetic of A3.O.15. This is an accounting lemma,
not a construction of the missing structural deletion certificates. -/
theorem common_budget_max {L T E c₁ c₂ c₃ δ : ℝ}
    (hL : 0 ≤ L) (hT : 0 ≤ T) (hE : 0 ≤ E) (hb : L + T + E ≤ δ)
    (hc : 0 ≤ max c₁ (max c₂ c₃)) :
    c₁ * L + c₂ * T + c₃ * E ≤ max c₁ (max c₂ c₃) * δ := by
  have h₁ := mul_le_mul_of_nonneg_right (le_max_left c₁ (max c₂ c₃)) hL
  have h₂ := mul_le_mul_of_nonneg_right ((le_max_left c₂ c₃).trans (le_max_right c₁ _)) hT
  have h₃ := mul_le_mul_of_nonneg_right ((le_max_right c₂ c₃).trans (le_max_right c₁ _)) hE
  have h₄ := mul_le_mul_of_nonneg_left hb hc
  nlinarith

end DirectionA
