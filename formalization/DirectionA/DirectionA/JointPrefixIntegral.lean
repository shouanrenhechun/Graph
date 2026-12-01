import DirectionA.JointPrefixFibers

namespace DirectionA
open Finset ForestBipartite DominationTransfer MeasureTheory
open scoped BigOperators Interval
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def jointThresholdIndicator (A B : Finset V) (k : ℕ) (S : Finset V) : ℝ := by
  classical exact if (S ∩ A).card = k ∧ (S ∩ B).card = k then 1 else 0

noncomputable def jointPrefixIntegral (A B : Finset V) (k : ℕ) : ℝ :=
  ∫ t : ℝ in 0..1, prefixMixture (jointThresholdIndicator A B k) (A ∪ B) t

/-- Paper O.6 in terms of the shared and private cardinalities. All guards
are explicit; the denominator is used only on the permitted indices. -/
noncomputable def jointPatternProbability (c u v k : ℕ) : ℝ :=
  (1 / (((c + u + v : ℕ) : ℝ) + 1)) *
    ∑ i ∈ jointPrefixIndices c u v k,
      ((c.choose i * (u.choose (k - i) * v.choose (k - i)) : ℕ) : ℝ) /
        ((c + u + v).choose (2 * k - i) : ℝ)

/-- Reindex the genuine prefix integral by the count selected from the shared
block. The coefficient is the cardinality of an explicitly bijective fiber. -/
theorem jointPrefixIntegral_eq_beta_sum (A B : Finset V) (k : ℕ) :
    jointPrefixIntegral A B k =
      ∑ i ∈ jointPrefixIndices (A ∩ B).card (A \ B).card (B \ A).card k,
        (((A ∩ B).card.choose i * ((A \ B).card.choose (k - i) * (B \ A).card.choose (k - i)) : ℕ) : ℝ) *
          betaMoment (2 * k - i) ((A ∪ B).card - (2 * k - i)) := by
  classical
  rw [jointPrefixIntegral, prefixMixture_integral]
  simp only [jointThresholdIndicator, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  change (∑ S ∈ jointPrefixSubsets A B k, betaMoment S.card ((A ∪ B).card - S.card)) = _
  have hs := Finset.sum_fiberwise_of_maps_to
    (s := jointPrefixSubsets A B k)
    (t := jointPrefixIndices (A ∩ B).card (A \ B).card (B \ A).card k)
    (g := fun S : Finset V => (S ∩ (A ∩ B)).card)
    (fun S hS => jointPrefixSubsets_index A B S k hS)
    (fun S => betaMoment S.card ((A ∪ B).card - S.card))
  rw [← hs]
  apply sum_congr rfl
  intro i hi
  have hik := ((mem_jointPrefixIndices _ _ _ _ _).mp hi).2.1
  change (∑ S ∈ jointPrefixFiber A B k i, betaMoment S.card ((A ∪ B).card - S.card)) = _
  rw [sum_congr rfl (fun S hS => congrArg (fun n => betaMoment n ((A ∪ B).card - n))
    (jointPrefixFiber_subset_card A B S k i hik hS))]
  simp only [sum_const, nsmul_eq_mul, jointPrefixFiber_card A B k i hik]

/-- The general double-threshold integral equals the paper's finite binomial
sum, for arbitrary finite A and B, including an empty shared or private block. -/
theorem jointPrefixIntegral_formula (A B : Finset V) (k : ℕ) :
    jointPrefixIntegral A B k =
      jointPatternProbability (A ∩ B).card (A \ B).card (B \ A).card k := by
  classical
  have hd := joint_blocks_disjoint A B
  have hT : (A ∪ B).card = (A ∩ B).card + (A \ B).card + (B \ A).card := by
    rw [← joint_blocks_union, card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd.2.1, hd.2.2⟩),
      card_union_of_disjoint hd.1]
  rw [jointPrefixIntegral_eq_beta_sum, jointPatternProbability, mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [betaMoment_inverse_choose _ _ (jointPrefixIndices_degree A B k i hi), hT]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem jointPatternProbability_six_zero : jointPatternProbability 0 3 3 1 = (3 : ℝ) / 35 := by
  have hi : jointPrefixIndices 0 3 3 1 = {0} := by
    ext i
    simp only [mem_jointPrefixIndices, mem_singleton]
    omega
  norm_num [jointPatternProbability, hi, Nat.choose_succ_succ]

theorem jointPatternProbability_six_one : jointPatternProbability 1 2 2 1 = (1 : ℝ) / 10 := by
  have hi : jointPrefixIndices 1 2 2 1 = {0, 1} := by
    ext i
    simp only [mem_jointPrefixIndices, mem_insert, mem_singleton]
    omega
  norm_num [jointPatternProbability, hi, Nat.choose_succ_succ]

theorem jointPatternProbability_six_two : jointPatternProbability 2 1 1 1 = (2 : ℝ) / 15 := by
  have hi : jointPrefixIndices 2 1 1 1 = {0, 1} := by
    ext i
    simp only [mem_jointPrefixIndices, mem_insert, mem_singleton]
    omega
  norm_num [jointPatternProbability, hi, Nat.choose_succ_succ]

theorem jointPrefixIntegral_six_zero (A B : Finset V) (hc : (A ∩ B).card = 0)
    (hu : (A \ B).card = 3) (hv : (B \ A).card = 3) : jointPrefixIntegral A B 1 = (3 : ℝ) / 35 := by
  rw [jointPrefixIntegral_formula, hc, hu, hv]
  exact jointPatternProbability_six_zero

theorem jointPrefixIntegral_six_one (A B : Finset V) (hc : (A ∩ B).card = 1)
    (hu : (A \ B).card = 2) (hv : (B \ A).card = 2) : jointPrefixIntegral A B 1 = (1 : ℝ) / 10 := by
  rw [jointPrefixIntegral_formula, hc, hu, hv]
  exact jointPatternProbability_six_one

theorem jointPrefixIntegral_six_two (A B : Finset V) (hc : (A ∩ B).card = 2)
    (hu : (A \ B).card = 1) (hv : (B \ A).card = 1) : jointPrefixIntegral A B 1 = (2 : ℝ) / 15 := by
  rw [jointPrefixIntegral_formula, hc, hu, hv]
  exact jointPatternProbability_six_two

end DirectionA
