import DirectionA.CriticalDefectPacking

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def criticalLocalCoefficient (k : ℕ) : ℝ :=
  2*(2*(k:ℝ)+1)*(2*(k:ℝ)+4+3*(2*(k:ℝ)+1)*(2*(k:ℝ)))

noncomputable def criticalExchangeCoefficient (k : ℕ) : ℝ :=
  12*radiusThreeCost (2*k+1)*(2*(k:ℝ)+1)^2

noncomputable def criticalPurificationCoefficient (k : ℕ) : ℝ :=
  max (criticalLocalCoefficient k) (criticalExchangeCoefficient k)

noncomputable def criticalPurificationLabels {G : SimpleGraph V} (K : Allocation G) (k : ℕ) : Finset V :=
  criticalBadCores K k ∪ nonCleanGood G K.C (criticalGoodCores K k)

noncomputable def criticalPurificationDeletion {G : SimpleGraph V} (K : Allocation G) (k : ℕ) : Finset V :=
  ownedCoreDeletion K (criticalPurificationLabels K k)

theorem critical_purification_labels_subset {G : SimpleGraph V} (K : Allocation G) (k : ℕ) :
    criticalPurificationLabels K k ⊆ K.C := by
  apply union_subset (filter_subset _ _)
  exact (filter_subset _ _).trans (filter_subset _ _)

theorem critical_bad_owned_card {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hMax : MaxDegreeLE G (2*k+3)) :
    (ownedCoreDeletion K (criticalBadCores K k)).card ≤ (2*k+4)*(criticalBadCores K k).card := by
  apply ownedCoreDeletion_card K _ (2*k+4)
  intro c hc
  have hd := K.local_degree_bound (2*k+3) hMax c (mem_filter.mp hc).1
  omega

theorem critical_near_bad_owned_card {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G (2*k+3)) :
    (ownedCoreDeletion K (nearBadGood G K.C (criticalGoodCores K k))).card ≤
      3*(2*k+1)*(2*k)*(criticalBadCores K k).card := by
  have hn := nearBadGood_owned_card K (criticalGoodCores K k) (filter_subset _ _) (2*k+1) 3
    (fun _ hc => (mem_filter.mp hc).2.2.le)
    (fun _ hc => by rw [(mem_filter.mp hc).2.1])
  have hb := critical_bad_degree_sum K k hK hMax
  have hm := Nat.mul_le_mul_left (3*(2*k+1)) hb
  exact hn.trans (by simpa only [Nat.mul_assoc] using hm)

theorem critical_nonclean_owned_budget {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hk : 1 ≤ k) (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G (2*k+3)) :
    ((ownedCoreDeletion K (nonCleanGood G K.C (criticalGoodCores K k))).card:ℝ) ≤
      3*(2*(k:ℝ)+1)*(2*(k:ℝ))*(2*(2*(k:ℝ)+1))*
        (∑ c ∈ K.C, localLoss (2*k+3) k (K.part c).card (degreeIn G K.C c)) +
      criticalExchangeCoefficient k*selectionGap K k := by
  have hs := ownedCoreDeletion_mono K (nonCleanGood_cover G K.C (criticalGoodCores K k) (filter_subset _ _))
  rw [ownedCoreDeletion_union] at hs
  have hc := (card_le_card hs).trans (card_union_le _ _)
  have hcR : ((ownedCoreDeletion K (nonCleanGood G K.C (criticalGoodCores K k))).card:ℝ) ≤
      (ownedCoreDeletion K (nearBadGood G K.C (criticalGoodCores K k))).card +
      (ownedCoreDeletion K (candidateEndpoints (eligibleDefectEdges G K.C (criticalGoodCores K k))
        Prod.fst Prod.snd)).card := by exact_mod_cast hc
  have hn : ((ownedCoreDeletion K (nearBadGood G K.C (criticalGoodCores K k))).card:ℝ) ≤
      3*(2*(k:ℝ)+1)*(2*(k:ℝ))*(criticalBadCores K k).card := by
    exact_mod_cast critical_near_bad_owned_card K k hK hMax
  have hm := mul_le_mul_of_nonneg_left (critical_bad_core_card_budget K k hMax)
    (by positivity : 0 ≤ 3*(2*(k:ℝ)+1)*(2*(k:ℝ)))
  have he := critical_eligible_deletion_bound K k hk
  unfold criticalExchangeCoefficient
  nlinarith

/-- The separate local-loss and exchange-surplus charges share the original
allocation budget; the two deficit payments are not added twice. -/
theorem critical_purification_split_budget {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hk : 1 ≤ k) (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G (2*k+3)) :
    ((criticalPurificationDeletion K k).card:ℝ) ≤
      criticalLocalCoefficient k*
        (∑ c ∈ K.C, localLoss (2*k+3) k (K.part c).card (degreeIn G K.C c)) +
      criticalExchangeCoefficient k*selectionGap K k := by
  have hc : (criticalPurificationDeletion K k).card ≤
      (ownedCoreDeletion K (criticalBadCores K k)).card +
      (ownedCoreDeletion K (nonCleanGood G K.C (criticalGoodCores K k))).card := by
    unfold criticalPurificationDeletion criticalPurificationLabels
    rw [ownedCoreDeletion_union]
    exact card_union_le _ _
  have hcR : ((criticalPurificationDeletion K k).card:ℝ) ≤
      (ownedCoreDeletion K (criticalBadCores K k)).card +
      (ownedCoreDeletion K (nonCleanGood G K.C (criticalGoodCores K k))).card := by exact_mod_cast hc
  have hb : ((ownedCoreDeletion K (criticalBadCores K k)).card:ℝ) ≤
      (2*(k:ℝ)+4)*(criticalBadCores K k).card := by exact_mod_cast critical_bad_owned_card K k hMax
  have hm := mul_le_mul_of_nonneg_left (critical_bad_core_card_budget K k hMax)
    (by positivity : 0 ≤ 2*(k:ℝ)+4)
  have hn := critical_nonclean_owned_budget K k hk hK hMax
  unfold criticalLocalCoefficient
  nlinarith

theorem criticalPurificationCoefficient_nonneg (k : ℕ) : 0 ≤ criticalPurificationCoefficient k := by
  have ha : 0 ≤ criticalLocalCoefficient k := by unfold criticalLocalCoefficient; positivity
  exact ha.trans (le_max_left _ _)

/-- Paper H.14, including its actual deletion set and exact P coefficient. -/
theorem critical_purification_deletion_budget {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hk : 1 ≤ k) (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G (2*k+3)) :
    ((criticalPurificationDeletion K k).card:ℝ) ≤ criticalPurificationCoefficient k*halfDeficit G k := by
  have hl : 0 ≤ ∑ c ∈ K.C, localLoss (2*k+3) k (K.part c).card (degreeIn G K.C c) :=
    sum_nonneg (fun c hc => localLoss_nonneg (2*k+3) k _ _ (card_pos.mpr (K.part_nonempty c hc))
      (K.local_degree_bound _ hMax c hc))
  have ht := selectionGap_nonneg K k
  have ha := mul_le_mul_of_nonneg_right
    (show criticalLocalCoefficient k ≤ criticalPurificationCoefficient k from le_max_left _ _) hl
  have hb := mul_le_mul_of_nonneg_right
    (show criticalExchangeCoefficient k ≤ criticalPurificationCoefficient k from le_max_right _ _) ht
  have hc := mul_le_mul_of_nonneg_left (half_allocation_budget K (2*k+3) k (by omega))
    (criticalPurificationCoefficient_nonneg k)
  have hx := critical_purification_split_budget K k hk hK hMax
  linarith

theorem criticalPurificationCoefficient_one : criticalPurificationCoefficient 1 = 3240 := by
  norm_num [criticalPurificationCoefficient,criticalLocalCoefficient,criticalExchangeCoefficient,
    radiusThreeCost_polynomial]

end DirectionA
