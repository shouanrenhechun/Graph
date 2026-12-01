import DirectionA.ExactGainPacking

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/- Shared deterministic accounting: one actual candidate-deletion bound is
propagated through the unchanged structural, ownership and matching sets. -/

theorem nonclean_good_deletion_from_candidate {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ)
    (cost : ℝ)
    (hCandidate : ((ownedCoreDeletion K (candidateEndpoints
      (eligibleDefectEdges G K.C (goodCores K Δ k)) Prod.fst Prod.snd)).card : ℝ) ≤
        cost * selectionGap K k) :
    ((noncleanCoreDeletion K Δ k).card : ℝ) ≤
      (goodSizeCap Δ k : ℝ) * goodDegreeBound Δ k *
        (∑ b ∈ badCores K Δ k, (degreeIn G K.C b : ℝ)) +
      cost * selectionGap K k := by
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
  have he := hCandidate
  change ((ownedCoreDeletion K (candidateEndpoints E Prod.fst Prod.snd)).card : ℝ) ≤ _ at he
  linarith

theorem structural_core_deletion_from_candidate {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ)
    (cost : ℝ)
    (hCandidate : ((ownedCoreDeletion K (candidateEndpoints
      (eligibleDefectEdges G K.C (goodCores K Δ k)) Prod.fst Prod.snd)).card : ℝ) ≤
        cost * selectionGap K k) :
    ((structuralCoreDeletion K Δ k).card : ℝ) ≤
      (∑ b ∈ badCores K Δ k, (((K.part b).card : ℝ) + 1 +
        (goodSizeCap Δ k : ℝ) * goodDegreeBound Δ k * degreeIn G K.C b)) +
      cost * selectionGap K k := by
  classical
  have hB : ((ownedCoreDeletion K (badCores K Δ k)).card : ℝ) ≤
      ∑ b ∈ badCores K Δ k, (((K.part b).card : ℝ) + 1) := by exact_mod_cast ownedCoreDeletion_card_sum K (badCores K Δ k)
  have hN := nonclean_good_deletion_from_candidate K Δ k hlarge cost hCandidate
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

theorem preMatching_deletion_from_candidate {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ)
    (cost : ℝ)
    (hCandidate : ((ownedCoreDeletion K (candidateEndpoints
      (eligibleDefectEdges G K.C (goodCores K Δ k)) Prod.fst Prod.snd)).card : ℝ) ≤
        cost * selectionGap K k) :
    ((preMatchingDeletion K Δ k).card : ℝ) ≤
      (∑ b ∈ badCores K Δ k, (((K.part b).card : ℝ) + 1 +
        (goodSizeCap Δ k : ℝ) * goodDegreeBound Δ k * degreeIn G K.C b +
        (maximumGoodBlockSize Δ k : ℝ) * ((Δ : ℝ) - degreeIn G K.C b - (K.part b).card))) +
      cost * selectionGap K k := by
  classical
  have hs := structural_core_deletion_from_candidate K Δ k hlarge cost hCandidate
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

theorem matching_stage_deletion_from_candidate {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ) (M : Finset (V × V))
    (cost : ℝ)
    (hCandidate : ((ownedCoreDeletion K (candidateEndpoints
      (eligibleDefectEdges G K.C (goodCores K Δ k)) Prod.fst Prod.snd)).card : ℝ) ≤
        cost * selectionGap K k) :
    ((matchingStageDeletion K Δ k M).card : ℝ) ≤
      (∑ b ∈ badCores K Δ k, (((K.part b).card : ℝ) + 1 +
        (goodSizeCap Δ k : ℝ) * goodDegreeBound Δ k * degreeIn G K.C b +
        (maximumGoodBlockSize Δ k : ℝ) * ((Δ : ℝ) - degreeIn G K.C b - (K.part b).card))) +
      cost * selectionGap K k + 2 * maximumGoodBlockSize Δ k * M.card := by
  have hp := preMatching_deletion_from_candidate K Δ k hlarge hΔ cost hCandidate
  have hm : ((matchingBlockDeletion K Δ k M).card : ℝ) ≤
      2 * maximumGoodBlockSize Δ k * M.card := by exact_mod_cast matchingBlockDeletion_card_bound K Δ k M
  have hc : ((matchingStageDeletion K Δ k M).card : ℝ) ≤
      (preMatchingDeletion K Δ k).card + (matchingBlockDeletion K Δ k M).card := by
    exact_mod_cast card_union_le (preMatchingDeletion K Δ k) (matchingBlockDeletion K Δ k M)
  linarith

end DirectionA
