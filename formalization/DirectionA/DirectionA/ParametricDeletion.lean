import DirectionA.OptimizedBadCost

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]

/-- Parameter coefficient using the proved polynomial local exchange gain.
This is not the paper's exact finite-pattern lambda*. -/
noncomputable def goodExchangeCoefficient (Δ k : ℕ) : ℝ :=
  (goodSizeCap Δ k : ℝ) * radiusThreeCost (goodDegreeBound Δ k) /
    uniformSwitchCoefficient (goodDegreeBound Δ k) k (goodWeightFloor Δ k)

theorem goodExchangeCoefficient_nonneg (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) :
    0 ≤ goodExchangeCoefficient Δ k := by
  have hp := good_uniform_parameter_bounds Δ k hlarge
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (radiusThreeCost_nonneg _ (by omega)))
    (uniformSwitchCoefficient_pos _ _ hp.1 hp.2.2.1).le

theorem goodExchangeCoefficient_le (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) :
    goodExchangeCoefficient Δ k ≤ 32 * (Δ : ℝ)^6 := by
  have hp := good_uniform_parameter_bounds Δ k hlarge
  exact exchange_cost_polynomial_bound Δ _ k _ _ hp.1 hp.2.1 hp.2.2.1
    (Nat.cast_nonneg _) hp.2.2.2

theorem candidate_owned_deletion_parametric {G : SimpleGraph V} (K : Allocation G) (k D A : ℕ)
    (wmin : ℝ) (S : Finset V) (hS : S ⊆ K.C) (hD2 : 2 ≤ D)
    (hD : ∀ x ∈ S, degreeIn G S x ≤ D) (hwmin : 0 < wmin)
    (E : Finset ι) (u v : ι → V)
    (hu : ∀ i ∈ E, u i ∈ K.C) (hv : ∀ i ∈ E, v i ∈ K.C) (hAdj : ∀ i ∈ E, G.Adj (u i) (v i))
    (hdu0 : ∀ i ∈ E, 2 * k + 2 ≤ degreeIn G K.C (u i))
    (hdv0 : ∀ i ∈ E, 2 * k + 2 ≤ degreeIn G K.C (v i))
    (hdu : ∀ i ∈ E, degreeIn G K.C (u i) ≤ D) (hdv : ∀ i ∈ E, degreeIn G K.C (v i) ≤ D)
    (hwu : ∀ i ∈ E, wmin ≤ (K.part (u i)).card - (1 : ℝ))
    (hwv : ∀ i ∈ E, wmin ≤ (K.part (v i)).card - (1 : ℝ))
    (hne : ∀ i ∈ E, closedWithin G K.C (u i) ≠ closedWithin G K.C (v i))
    (hblock : ∀ i ∈ E, swapBlock G K.C (u i) (v i) ⊆ S)
    (hA : ∀ x ∈ candidateEndpoints E u v, (K.part x).card + 1 ≤ A) :
    ((ownedCoreDeletion K (candidateEndpoints E u v)).card : ℝ) ≤
      ((A : ℝ) * radiusThreeCost D / uniformSwitchCoefficient D k wmin) * selectionGap K k := by
  obtain ⟨s, hs, hdis, hcover, hb⟩ := exists_defect_packing_budget G K.C k D
    (fun c => (K.part c).card - (1 : ℝ)) wmin E u v hu hv hAdj hdu0 hdv0 hdu hdv hwmin.le hwu hwv hne
  change (s.card : ℝ) * uniformSwitchCoefficient D k wmin ≤ selectionGap K k at hb
  exact packing_owned_deletion_budget K k D A wmin S hS hD2 hD hwmin
    E s hs u v hAdj hblock hcover hA hb

theorem eligible_good_deletion_parametric {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) :
    ((ownedCoreDeletion K (candidateEndpoints (eligibleDefectEdges G K.C (goodCores K Δ k))
      Prod.fst Prod.snd)).card : ℝ) ≤ goodExchangeCoefficient Δ k * selectionGap K k := by
  let S := goodCores K Δ k
  let E := eligibleDefectEdges G K.C S
  have hp := good_uniform_parameter_bounds Δ k hlarge
  have hE : ∀ e ∈ E, e.1 ∈ K.C ∧ e.2 ∈ K.C ∧ G.Adj e.1 e.2 ∧
      closedWithin G K.C e.1 ≠ closedWithin G K.C e.2 ∧ swapBlock G K.C e.1 e.2 ⊆ S :=
    fun e he => (mem_eligibleDefectEdges G K.C S e).mp he
  have hgu : ∀ e ∈ E, e.1 ∈ S := fun e he => (hE e he).2.2.2.2 (mem_insert_self _ _)
  have hgv : ∀ e ∈ E, e.2 ∈ S := fun e he => (hE e he).2.2.2.2 (mem_insert_of_mem (mem_insert_self _ _))
  exact candidate_owned_deletion_parametric K k (goodDegreeBound Δ k) (goodSizeCap Δ k)
    (goodWeightFloor Δ k) S sdiff_subset hp.1 (good_restricted_degree_bound K Δ k hlarge)
    hp.2.2.1 E Prod.fst Prod.snd
    (fun e he => (hE e he).1) (fun e he => (hE e he).2.1) (fun e he => (hE e he).2.2.1)
    (fun e he => (good_core_data K Δ k hlarge (hgu e he)).1)
    (fun e he => (good_core_data K Δ k hlarge (hgv e he)).1)
    (fun e he => (good_core_data K Δ k hlarge (hgu e he)).2.1)
    (fun e he => (good_core_data K Δ k hlarge (hgv e he)).2.1)
    (fun e he => (good_core_data K Δ k hlarge (hgu e he)).2.2.1)
    (fun e he => (good_core_data K Δ k hlarge (hgv e he)).2.2.1)
    (fun e he => (hE e he).2.2.2.1) (fun e he => (hE e he).2.2.2.2)
    (fun x hx => (good_core_data K Δ k hlarge (eligible_endpoints_good G K.C S hx)).2.2.2)

theorem nonclean_good_deletion_parametric {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) :
    ((noncleanCoreDeletion K Δ k).card : ℝ) ≤
      (goodSizeCap Δ k : ℝ) * goodDegreeBound Δ k *
        (∑ b ∈ badCores K Δ k, (degreeIn G K.C b : ℝ)) +
      goodExchangeCoefficient Δ k * selectionGap K k := by
  classical
  let S := goodCores K Δ k
  let E := eligibleDefectEdges G K.C S
  have hsub := ownedCoreDeletion_mono K (nonCleanGood_cover G K.C S sdiff_subset)
  rw [ownedCoreDeletion_union] at hsub
  have hc := (card_le_card hsub).trans (card_union_le (ownedCoreDeletion K (nearBadGood G K.C S))
    (ownedCoreDeletion K (candidateEndpoints E Prod.fst Prod.snd)))
  have hn := nearBadGood_owned_card K S sdiff_subset (goodDegreeBound Δ k) (goodSizeCap Δ k)
    (fun x hx => (good_core_data K Δ k hlarge hx).2.1)
    (fun x hx => (good_core_data K Δ k hlarge hx).2.2.2)
  rw [bad_complement_good K Δ k] at hn
  have hnR : ((ownedCoreDeletion K (nearBadGood G K.C S)).card : ℝ) ≤
      (goodSizeCap Δ k : ℝ) * goodDegreeBound Δ k *
        (∑ b ∈ badCores K Δ k, (degreeIn G K.C b : ℝ)) := by exact_mod_cast hn
  have hcR : ((noncleanCoreDeletion K Δ k).card : ℝ) ≤
      (ownedCoreDeletion K (nearBadGood G K.C S)).card +
        (ownedCoreDeletion K (candidateEndpoints E Prod.fst Prod.snd)).card := by exact_mod_cast hc
  have he := eligible_good_deletion_parametric K Δ k hlarge
  change ((ownedCoreDeletion K (candidateEndpoints E Prod.fst Prod.snd)).card : ℝ) ≤ _ at he
  linarith

theorem structural_core_deletion_parametric {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) :
    ((structuralCoreDeletion K Δ k).card : ℝ) ≤
      (∑ b ∈ badCores K Δ k, (((K.part b).card : ℝ) + 1 +
        (goodSizeCap Δ k : ℝ) * goodDegreeBound Δ k * degreeIn G K.C b)) +
      goodExchangeCoefficient Δ k * selectionGap K k := by
  classical
  have hB : ((ownedCoreDeletion K (badCores K Δ k)).card : ℝ) ≤
      ∑ b ∈ badCores K Δ k, (((K.part b).card : ℝ) + 1) := by exact_mod_cast ownedCoreDeletion_card_sum K (badCores K Δ k)
  have hN := nonclean_good_deletion_parametric K Δ k hlarge
  have hc : (structuralCoreDeletion K Δ k).card ≤
      (ownedCoreDeletion K (badCores K Δ k)).card + (noncleanCoreDeletion K Δ k).card := by
    unfold structuralCoreDeletion structuralCoreLabels
    rw [ownedCoreDeletion_union]
    exact card_union_le _ _
  have hcR : ((structuralCoreDeletion K Δ k).card : ℝ) ≤
      (ownedCoreDeletion K (badCores K Δ k)).card + (noncleanCoreDeletion K Δ k).card := by exact_mod_cast hc
  have he : (∑ b ∈ badCores K Δ k, (((K.part b).card : ℝ) + 1 +
      (goodSizeCap Δ k : ℝ) * goodDegreeBound Δ k * degreeIn G K.C b)) =
      (∑ b ∈ badCores K Δ k, (((K.part b).card : ℝ) + 1)) +
        (goodSizeCap Δ k : ℝ) * goodDegreeBound Δ k *
          (∑ b ∈ badCores K Δ k, (degreeIn G K.C b : ℝ)) := by
    simp only [sum_add_distrib, mul_sum]
  rw [he]
  linarith

theorem preMatching_deletion_parametric {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ) :
    ((preMatchingDeletion K Δ k).card : ℝ) ≤
      (∑ b ∈ badCores K Δ k, (((K.part b).card : ℝ) + 1 +
        (goodSizeCap Δ k : ℝ) * goodDegreeBound Δ k * degreeIn G K.C b +
        (maximumGoodBlockSize Δ k : ℝ) * ((Δ : ℝ) - degreeIn G K.C b - (K.part b).card))) +
      goodExchangeCoefficient Δ k * selectionGap K k := by
  classical
  have hs := structural_core_deletion_parametric K Δ k hlarge
  have hp : ((pollutionDeletion K Δ k).card : ℝ) ≤ (maximumGoodBlockSize Δ k : ℝ) *
      ∑ b ∈ badCores K Δ k, ((Δ - degreeIn G K.C b - (K.part b).card : ℕ) : ℝ) := by
    exact_mod_cast pollutionDeletion_card_bound K Δ k hΔ
  have hc : ((preMatchingDeletion K Δ k).card : ℝ) ≤
      (structuralCoreDeletion K Δ k).card + (pollutionDeletion K Δ k).card := by
    exact_mod_cast card_union_le (structuralCoreDeletion K Δ k) (pollutionDeletion K Δ k)
  have he : (∑ b ∈ badCores K Δ k, ((Δ - degreeIn G K.C b - (K.part b).card : ℕ) : ℝ)) =
      ∑ b ∈ badCores K Δ k, ((Δ : ℝ) - degreeIn G K.C b - (K.part b).card) := by
    exact sum_congr rfl (fun b hb => ownership_slack_cast K Δ hΔ (mem_filter.mp hb).1)
  rw [he] at hp
  simp only [sum_add_distrib, mul_sum] at hs hp ⊢
  linarith

theorem matching_stage_deletion_parametric {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ) (M : Finset (V × V)) :
    ((matchingStageDeletion K Δ k M).card : ℝ) ≤
      (∑ b ∈ badCores K Δ k, (((K.part b).card : ℝ) + 1 +
        (goodSizeCap Δ k : ℝ) * goodDegreeBound Δ k * degreeIn G K.C b +
        (maximumGoodBlockSize Δ k : ℝ) * ((Δ : ℝ) - degreeIn G K.C b - (K.part b).card))) +
      goodExchangeCoefficient Δ k * selectionGap K k + 2 * maximumGoodBlockSize Δ k * M.card := by
  have hp := preMatching_deletion_parametric K Δ k hlarge hΔ
  have hm : ((matchingBlockDeletion K Δ k M).card : ℝ) ≤
      2 * maximumGoodBlockSize Δ k * M.card := by exact_mod_cast matchingBlockDeletion_card_bound K Δ k M
  have hc : ((matchingStageDeletion K Δ k M).card : ℝ) ≤
      (preMatchingDeletion K Δ k).card + (matchingBlockDeletion K Δ k M).card := by
    exact_mod_cast card_union_le (preMatchingDeletion K Δ k) (matchingBlockDeletion K Δ k M)
  linarith

end DirectionA
