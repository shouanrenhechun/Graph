import DirectionA.UniformCoronaStability

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def positiveLocalTypes (Δ k : ℕ) : Finset (ℕ × ℕ) := by
  classical exact ((Icc 1 Δ) ×ˢ (range (Δ + 1))).filter fun p =>
    p.2 + p.1 ≤ Δ ∧ 0 < localLoss Δ k p.1 p.2

theorem mem_positiveLocalTypes (Δ k a d : ℕ) :
    (a, d) ∈ positiveLocalTypes Δ k ↔ 1 ≤ a ∧ d + a ≤ Δ ∧ 0 < localLoss Δ k a d := by
  classical
  constructor
  · intro h
    obtain ⟨hb, hd, hl⟩ := mem_filter.mp h
    have ha := (mem_Icc.mp (mem_product.mp hb).1).1
    exact ⟨ha, hd, hl⟩
  · rintro ⟨ha, hd, hl⟩
    apply mem_filter.mpr
    exact ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨ha, by omega⟩, mem_range.mpr (by omega)⟩, hd, hl⟩

theorem positiveLocalTypes_nonempty (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) :
    (positiveLocalTypes Δ k).Nonempty := by
  refine ⟨(1, 0), (mem_positiveLocalTypes Δ k 1 0).mpr ⟨le_rfl, by omega, ?_⟩⟩
  have hc := constant_gt_half Δ k hlarge
  simp only [localLoss, Nat.cast_one, sub_self, mul_zero, add_zero]
  linarith

/-- Paper O.5, using all positive-loss integer types and the exact maximum
optimal part size; it is a proved finite maximum, not a supplied coefficient. -/
noncomputable def optimizedBadCoefficient (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) : ℝ :=
  (positiveLocalTypes Δ k).sup' (positiveLocalTypes_nonempty Δ k hlarge)
    (fun p => badCoreCost Δ k p.1 p.2 / localLoss Δ k p.1 p.2)

theorem optimizedBadCoefficient_le (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) :
    optimizedBadCoefficient Δ k hlarge ≤ 4 * (Δ : ℝ)^6 := by
  classical
  apply Finset.sup'_le
  intro p hp
  obtain ⟨ha, hd, hl⟩ := (mem_positiveLocalTypes Δ k p.1 p.2).mp hp
  apply (div_le_iff₀ hl).mpr
  exact badCoreCost_le_localLoss Δ k _ _ hlarge ha hd hl

theorem badCoreCost_le_optimized (Δ k a d : ℕ) (hlarge : 2 * k + 4 ≤ Δ)
    (ha : 1 ≤ a) (hd : d + a ≤ Δ) (hl : 0 < localLoss Δ k a d) :
    badCoreCost Δ k a d ≤ optimizedBadCoefficient Δ k hlarge * localLoss Δ k a d := by
  classical
  have hmem := (mem_positiveLocalTypes Δ k a d).mpr ⟨ha, hd, hl⟩
  have hh := Finset.le_sup' (fun p : ℕ × ℕ => badCoreCost Δ k p.1 p.2 / localLoss Δ k p.1 p.2) hmem
  exact (div_le_iff₀ hl).mp hh

theorem optimizedBadCoefficient_nonneg (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) :
    0 ≤ optimizedBadCoefficient Δ k hlarge := by
  have hl : 0 < localLoss Δ k 1 0 := by
    have hc := constant_gt_half Δ k hlarge
    simp only [localLoss, Nat.cast_one, sub_self, mul_zero, add_zero]
    linarith
  have hc : 0 ≤ badCoreCost Δ k 1 0 := by
    have hΔ : (1 : ℝ) ≤ Δ := by exact_mod_cast (by omega : 1 ≤ Δ)
    have hs : 0 ≤ (Δ : ℝ) - 1 := by linarith
    have hm := mul_nonneg (Nat.cast_nonneg (maximumGoodBlockSize Δ k) : (0 : ℝ) ≤ maximumGoodBlockSize Δ k) hs
    unfold badCoreCost
    norm_num
    nlinarith
  have hb := badCoreCost_le_optimized Δ k 1 0 hlarge le_rfl (by omega) hl
  nlinarith

theorem bad_core_cost_le_optimized_sum {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ) :
    (∑ b ∈ badCores K Δ k, badCoreCost Δ k (K.part b).card (degreeIn G K.C b)) ≤
      optimizedBadCoefficient Δ k hlarge *
        (∑ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v)) := by
  classical
  have hn : ∀ v ∈ K.C, 0 ≤ localLoss Δ k (K.part v).card (degreeIn G K.C v) := by
    intro v hv
    exact localLoss_nonneg Δ k _ _ (card_pos.mpr (K.part_nonempty v hv)) (K.local_degree_bound Δ hΔ v hv)
  have hp : ∀ b ∈ badCores K Δ k,
      badCoreCost Δ k (K.part b).card (degreeIn G K.C b) ≤
        optimizedBadCoefficient Δ k hlarge * localLoss Δ k (K.part b).card (degreeIn G K.C b) := by
    intro b hb
    obtain ⟨hbC, hbad⟩ := mem_filter.mp hb
    have ha := card_pos.mpr (K.part_nonempty b hbC)
    have hd := K.local_degree_bound Δ hΔ b hbC
    have hne : localLoss Δ k (K.part b).card (degreeIn G K.C b) ≠ 0 :=
      fun hz => hbad ((localLoss_eq_zero_iff Δ k _ _ hlarge ha hd).mp hz)
    exact badCoreCost_le_optimized Δ k _ _ hlarge ha hd (lt_of_le_of_ne (hn b hbC) (Ne.symm hne))
  have hs := sum_le_sum hp
  rw [← mul_sum] at hs
  have hsub : (∑ b ∈ badCores K Δ k, localLoss Δ k (K.part b).card (degreeIn G K.C b)) ≤
      ∑ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun v hv _ => hn v hv)
  exact hs.trans (mul_le_mul_of_nonneg_left hsub (optimizedBadCoefficient_nonneg Δ k hlarge))

end DirectionA
