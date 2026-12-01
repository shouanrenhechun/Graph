import DirectionA.CriticalMatchingBudget

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem critical_clean_fullBlock_card {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (c : K.C) (hc : CleanCoreAt G K.C (criticalGoodCores K k) c) :
    (fullBlock K c.val).card = 3*(2*k+2) := by
  rw [fullBlock,allocation_block_card K _ (closedWithin_subset c.property)]
  have he : (∑ d ∈ closedWithin G K.C c.val, ((K.part d).card+1)) =
      ∑ _d ∈ closedWithin G K.C c.val, (3:ℕ) := by
    apply sum_congr rfl
    intro d hd
    rw [(mem_filter.mp (clean_closed_good G K.C _ hc hd)).2.1]
  rw [he]
  simp [(critical_clean_core_component_iso K k c hc).1,Nat.mul_comm]

noncomputable def criticalEndpointBlock {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (q : V) : Finset V :=
  if hq : q ∈ criticalCleanOutside K k then
    fullBlock K (Classical.choose (mem_filter.mp hq).2).val else ∅

theorem criticalEndpointBlock_cases {G : SimpleGraph V} (K : Allocation G) (k : ℕ) (q : V) :
    criticalEndpointBlock K k q = ∅ ∨ ∃ c : K.C,
      CleanCoreAt G K.C (criticalGoodCores K k) c ∧ q ∈ K.part c.val ∧
      criticalEndpointBlock K k q = fullBlock K c.val := by
  by_cases hq : q ∈ criticalCleanOutside K k
  · let c := Classical.choose (mem_filter.mp hq).2
    have hc := Classical.choose_spec (mem_filter.mp hq).2
    exact Or.inr ⟨c,hc.1,hc.2,by simp only [criticalEndpointBlock,dite_eq_left hq]; rfl⟩
  · exact Or.inl (by simp only [criticalEndpointBlock,dite_eq_right hq])

theorem criticalEndpointBlock_card {G : SimpleGraph V} (K : Allocation G) (k : ℕ) (q : V) :
    (criticalEndpointBlock K k q).card ≤ 3*(2*k+2) := by
  rcases criticalEndpointBlock_cases K k q with he | ⟨c,hc,_,he⟩
  · rw [he]; simp
  · rw [he,critical_clean_fullBlock_card K k c hc]

theorem critical_endpoint_in_block {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    {q : V} (hq : q ∈ criticalCleanOutside K k) : q ∈ criticalEndpointBlock K k q := by
  let c := Classical.choose (mem_filter.mp hq).2
  have hc := Classical.choose_spec (mem_filter.mp hq).2
  simp only [criticalEndpointBlock,dite_eq_left hq]
  exact part_subset_fullBlock K c.val hc.2

noncomputable def criticalMatchingBlockDeletion {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (M : Finset (V × V)) : Finset V := (matchingEndpoints M).biUnion (criticalEndpointBlock K k)

noncomputable def criticalMatchingStageDeletion {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (M : Finset (V × V)) : Finset V := criticalPurificationDeletion K k ∪ criticalMatchingBlockDeletion K k M

theorem critical_matching_block_card {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (M : Finset (V × V)) : (criticalMatchingBlockDeletion K k M).card ≤ 6*(2*k+2)*M.card := by
  have h1 := card_biUnion_le (s := matchingEndpoints M) (t := criticalEndpointBlock K k)
  have h2 : (∑ q ∈ matchingEndpoints M, (criticalEndpointBlock K k q).card) ≤
      ∑ _q ∈ matchingEndpoints M, 3*(2*k+2) := sum_le_sum (fun q _ => criticalEndpointBlock_card K k q)
  have h3 := Nat.mul_le_mul_left (3*(2*k+2)) (matchingEndpoints_card_bound M)
  simp only [sum_const,Nat.nsmul_eq_mul] at h2
  change (criticalMatchingBlockDeletion K k M).card ≤ _ at h1
  nlinarith

theorem critical_matching_endpoint_deleted {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (M : Finset (V × V))
    (hQ : ∀ e ∈ M, e.1 ∈ criticalCleanOutside K k ∧ e.2 ∈ criticalCleanOutside K k)
    {q : V} (hq : q ∈ matchingEndpoints M) : q ∈ criticalMatchingBlockDeletion K k M := by
  obtain ⟨e,he,hqe⟩ := mem_biUnion.mp hq
  have hqP : q ∈ criticalCleanOutside K k := by
    simp only [mem_insert,mem_singleton] at hqe
    rcases hqe with rfl | rfl
    · exact (hQ e he).1
    · exact (hQ e he).2
  exact mem_biUnion.mpr ⟨q,hq,critical_endpoint_in_block K k hqP⟩

theorem critical_matching_remaining_external_independent {G : SimpleGraph V} (K : Allocation G)
    (k : ℕ) (M : Finset (V × V))
    (hQ : ∀ e ∈ M, e.1 ∈ criticalCleanOutside K k ∧ e.2 ∈ criticalCleanOutside K k)
    (hmax : ∀ x ∈ criticalCleanOutside K k, ∀ y ∈ criticalCleanOutside K k,
      G.Adj x y → x ∈ matchingEndpoints M ∨ y ∈ matchingEndpoints M) :
    ∀ x ∈ criticalCleanOutside K k, x ∉ criticalMatchingStageDeletion K k M →
      ∀ y ∈ criticalCleanOutside K k, y ∉ criticalMatchingStageDeletion K k M → ¬ G.Adj x y := by
  intro x hx hxkeep y hy hykeep hxy
  rcases hmax x hx y hy hxy with hxM | hyM
  · exact hxkeep (mem_union_right _ (critical_matching_endpoint_deleted K k M hQ hxM))
  · exact hykeep (mem_union_right _ (critical_matching_endpoint_deleted K k M hQ hyM))

theorem critical_clean_fullBlocks_meet_eq {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    {c d : K.C} (hc : CleanCoreAt G K.C (criticalGoodCores K k) c)
    (hd : CleanCoreAt G K.C (criticalGoodCores K k) d)
    (hmeet : (fullBlock K c.val ∩ fullBlock K d.val).Nonempty) :
    fullBlock K c.val = fullBlock K d.val := by
  obtain ⟨x,hx⟩ := hmeet
  have hxCQ : x ∈ K.C ∪ K.Q := by rw [K.union_eq]; exact mem_univ _
  have hs : ∃ u ∈ closedWithin G K.C c.val, u ∈ closedWithin G K.C d.val := by
    rcases mem_union.mp hxCQ with hxC | hxQ
    · exact ⟨x,(fullBlock_core_iff K c.property hxC).mp (mem_inter.mp hx).1,
        (fullBlock_core_iff K d.property hxC).mp (mem_inter.mp hx).2⟩
    · obtain ⟨u,hu,hxu⟩ := exists_part_owner K hxQ
      exact ⟨u,(fullBlock_part_iff K c.property hu hxu).mp (mem_inter.mp hx).1,
        (fullBlock_part_iff K d.property hu hxu).mp (mem_inter.mp hx).2⟩
  obtain ⟨u,huc,hud⟩ := hs
  have he := (clean_closed_member_same G K.C _ hc huc).symm.trans
    (clean_closed_member_same G K.C _ hd hud)
  simp only [fullBlock,he]

theorem critical_matching_whole_block_retained {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (M : Finset (V × V)) (c : K.C) (hc : CleanCoreAt G K.C (criticalGoodCores K k) c)
    {x : V} (hx : x ∈ fullBlock K c.val) (hxkeep : x ∉ criticalMatchingStageDeletion K k M) :
    Disjoint (fullBlock K c.val) (criticalMatchingStageDeletion K k M) := by
  apply disjoint_left.mpr
  intro y hy hydel
  rcases mem_union.mp hydel with hyP | hyM
  · exact disjoint_left.mp (critical_clean_block_retained K k c hc) hy hyP
  · obtain ⟨q,hq,hyq⟩ := mem_biUnion.mp hyM
    rcases criticalEndpointBlock_cases K k q with he | ⟨d,hd,_,he⟩
    · rw [he] at hyq
      exact (notMem_empty _ hyq).elim
    · have heq := critical_clean_fullBlocks_meet_eq K k hc hd
        ⟨y,mem_inter.mpr ⟨hy,he ▸ hyq⟩⟩
      have hxq : x ∈ criticalEndpointBlock K k q := by rwa [he,← heq]
      exact hxkeep (mem_union_right _ (mem_biUnion.mpr ⟨q,hq,hxq⟩))

noncomputable def criticalPositiveStageCoefficient (k : ℕ) : ℝ :=
  max (criticalLocalCoefficient k) (max (criticalExchangeCoefficient k)
    ((6*(2*(k:ℝ)+2))/criticalMatchingProbability k))

theorem critical_matching_stage_budget {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hk : 1 ≤ k) (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G (2*k+3))
    (M : Finset (V × V)) (hM : DisjointEdgeEndpoints M) (he : ∀ e ∈ M, G.Adj e.1 e.2)
    (hQ : ∀ e ∈ M, e.1 ∈ criticalCleanOutside K k ∧ e.2 ∈ criticalCleanOutside K k) :
    ((criticalMatchingStageDeletion K k M).card:ℝ) ≤ criticalPositiveStageCoefficient k*halfDeficit G k := by
  have hc := card_union_le (criticalPurificationDeletion K k) (criticalMatchingBlockDeletion K k M)
  have hcR : ((criticalMatchingStageDeletion K k M).card:ℝ) ≤
      (criticalPurificationDeletion K k).card + (criticalMatchingBlockDeletion K k M).card := by exact_mod_cast hc
  have hb := critical_purification_split_budget K k hk hK hMax
  have hm : ((criticalMatchingBlockDeletion K k M).card:ℝ) ≤ 6*(2*(k:ℝ)+2)*M.card := by
    exact_mod_cast critical_matching_block_card K k M
  have hL : 0 ≤ ∑ c ∈ K.C, localLoss (2*k+3) k (K.part c).card (degreeIn G K.C c) :=
    sum_nonneg (fun c hc => localLoss_nonneg _ _ _ _ (card_pos.mpr (K.part_nonempty c hc))
      (K.local_degree_bound _ hMax c hc))
  have hp := criticalMatchingProbability_pos k hk
  have hbudget := critical_matching_common_budget K k hk hK M hM he hQ
  have hcoef : 0 ≤ criticalPositiveStageCoefficient k := by
    have ha : 0 ≤ criticalLocalCoefficient k := by unfold criticalLocalCoefficient; positivity
    exact ha.trans (le_max_left _ _)
  have hh := common_budget_max hL (selectionGap_nonneg K k)
    (mul_nonneg hp.le (Nat.cast_nonneg M.card)) hbudget hcoef
  have hcancel : (6*(2*(k:ℝ)+2)/criticalMatchingProbability k)*
      (criticalMatchingProbability k*M.card) = 6*(2*(k:ℝ)+2)*M.card := by
    field_simp
  change _ ≤ criticalPositiveStageCoefficient k*halfDeficit G k at hh
  rw [hcancel] at hh
  linarith

theorem criticalPositiveStageCoefficient_one : criticalPositiveStageCoefficient 1 = 3240 := by
  norm_num [criticalPositiveStageCoefficient,criticalLocalCoefficient,criticalExchangeCoefficient,
    criticalMatchingProbability,radiusThreeCost_polynomial]

theorem critical_clean_block_zero_disjoint {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (c : K.C) (hc : CleanCoreAt G K.C (criticalGoodCores K k) c) :
    Disjoint (criticalZeroVertices K) (fullBlock K c.val) := by
  apply disjoint_left.mpr
  intro x hxW hxB
  rcases mem_union.mp hxB with hxC | hxP
  · have hxg := clean_closed_good G K.C _ hc hxC
    have hxcore := (mem_filter.mp hxg).1
    have hxZ := (ownedCoreDeletion_core_iff K _ (filter_subset _ _) hxcore).mp hxW
    have h1 := (mem_filter.mp hxZ).2
    have h2 := (mem_filter.mp hxg).2.1
    omega
  · obtain ⟨d,hd,hxd⟩ := mem_biUnion.mp hxP
    have hdg := clean_closed_good G K.C _ hc hd
    have hdC := (mem_filter.mp hdg).1
    have hn : d ∉ criticalZeroCore K := by
      intro hz
      have h1 := (mem_filter.mp hz).2
      have h2 := (mem_filter.mp hdg).2.1
      omega
    exact disjoint_left.mp (retained_part_disjoint_owned K _ (filter_subset _ _) hdC hn) hxd hxW

theorem critical_matching_zero_preserved {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (M : Finset (V × V)) :
    Disjoint (criticalZeroVertices K) (criticalMatchingStageDeletion K k M) := by
  apply Finset.disjoint_union_right.mpr
  refine ⟨critical_zero_vertices_preserved K k,?_⟩
  apply disjoint_left.mpr
  intro x hxW hxD
  obtain ⟨q,_,hxq⟩ := mem_biUnion.mp hxD
  rcases criticalEndpointBlock_cases K k q with he | ⟨c,hc,_,he⟩
  · rw [he] at hxq
    exact (notMem_empty _ hxq).elim
  · exact disjoint_left.mp (critical_clean_block_zero_disjoint K k c hc) hxW (he ▸ hxq)

/-- An internally constructed maximal external matching with its actual
whole-block deletion, original-deficit fee and no remaining positive external edges. -/
theorem exists_critical_positive_matching_deletion {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hk : 1 ≤ k) (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G (2*k+3)) :
    ∃ M : Finset (V × V), IsOutsideMatching G (criticalCleanOutside K k) M ∧
      ((criticalMatchingStageDeletion K k M).card:ℝ) ≤ criticalPositiveStageCoefficient k*halfDeficit G k ∧
      ∀ x ∈ criticalCleanOutside K k, x ∉ criticalMatchingStageDeletion K k M →
        ∀ y ∈ criticalCleanOutside K k, y ∉ criticalMatchingStageDeletion K k M → ¬ G.Adj x y := by
  obtain ⟨M,hM,hmax⟩ := exists_maximal_outside_matching G (criticalCleanOutside K k)
  have hQ := fun e he => And.intro (hM.2 e he).1 (hM.2 e he).2.1
  exact ⟨M,hM,critical_matching_stage_budget K k hk hK hMax M hM.1
    (fun e he => (hM.2 e he).2.2) hQ,critical_matching_remaining_external_independent K k M hQ hmax⟩

end DirectionA
