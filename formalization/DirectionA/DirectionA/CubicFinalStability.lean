import DirectionA.CubicForbiddenMatching
import DirectionA.CubicSixWitness

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem cubic_final_positive_closed {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G 3)
    (X : Finset V) (hbase : criticalPurificationDeletion K 0 ⊆ X)
    (hforbid : ∀ q ∈ criticalCleanOutside K 0, q ∉ X →
      ∀ r ∈ criticalCleanOutside K 0, r ∉ X → ¬ (G.Adj q r ∧ CubicForbiddenPair K q r))
    (hcross : ∀ q ∈ criticalCleanOutside K 0, q ∉ X →
      ∀ z ∈ criticalZeroVertices K, ¬ G.Adj q z)
    (c : K.C) (hc : CleanCoreAt G K.C (criticalGoodCores K 0) c)
    (hwhole : Disjoint (fullBlock K c.val) X) :
    ∀ x ∈ fullBlock K c.val, ∀ y, y ∉ X → G.Adj x y → y ∈ fullBlock K c.val := by
  intro x hx y hykeep hxy
  rcases mem_union.mp hx with hxC | hxP
  · have hxg := clean_closed_good G K.C _ hc hxC
    have hyN : y ∈ neighbors G univ x := mem_filter.mpr ⟨mem_univ _,hxy⟩
    rw [critical_good_saturated K 0 hMax hxg] at hyN
    rcases mem_union.mp hyN with hyC | hyP
    · have hh : y ∈ closedWithin G K.C x := mem_insert_of_mem hyC
      rw [clean_closed_member_same G K.C _ hc hxC] at hh
      exact mem_union_left _ hh
    · exact mem_union_right _ (mem_biUnion.mpr ⟨x,hxC,hyP⟩)
  · obtain ⟨d,hd,hxd⟩ := mem_biUnion.mp hxP
    let d' : K.C := ⟨d,closedWithin_subset c.property hd⟩
    have hdc := cleanCoreAt_reachable G K.C _ hc
      ((clean_reachable_iff_closed G K.C _ hc d').mpr hd)
    have hdg := clean_closed_good G K.C _ hc hd
    have hp : x ∈ externalPrivateNeighbors G K.C d := (critical_good_private K 0 hK hdg).symm ▸ hxd
    have hxP : x ∈ criticalCleanOutside K 0 :=
      mem_filter.mpr ⟨K.part_subset d d'.property hxd,d',hdc,hxd⟩
    have hxkeep : x ∉ X := fun hh => disjoint_left.mp hwhole
      (mem_union_right _ (mem_biUnion.mpr ⟨d,hd,hxd⟩)) hh
    have hyCQ : y ∈ K.C ∪ K.Q := by rw [K.union_eq]; exact mem_univ _
    rcases mem_union.mp hyCQ with hyC | hyQ
    · have he := ((mem_externalPrivateNeighbors G K.C d x).mp hp).2.2 y hyC hxy.symm
      exact mem_union_left _ (he.symm ▸ hd)
    · rcases critical_remaining_external_split K 0 X hbase hyQ hykeep with hz | hyP
      · exact (hcross x hxP hxkeep y hz hxy).elim
      · obtain ⟨_,e,he,hye⟩ := critical_clean_outside_owner K 0 hyP
        by_cases heB : e.val ∈ closedWithin G K.C c.val
        · exact mem_union_right _ (mem_biUnion.mpr ⟨e.val,heB,hye⟩)
        · have hne : closedWithin G K.C d ≠ closedWithin G K.C e.val := by
            intro heq
            have hh : e.val ∈ closedWithin G K.C d := heq.symm ▸ mem_insert_self _ _
            rw [clean_closed_member_same G K.C _ hc hd] at hh
            exact heB hh
          exact (hforbid x hxP hxkeep y hyP hykeep
            ⟨hxy,d',e,hdc,he,hxd,hye,Or.inr hne⟩).elim

/-- General actual component transport for a retained full allocation block.
Its core closed-neighborhood definition supplies the internal root paths. -/
theorem retained_fullBlock_component_iso {G : SimpleGraph V} (K : Allocation G)
    (X : Finset V) (c : K.C) (hwhole : Disjoint (fullBlock K c.val) X)
    (hclosed : ∀ x ∈ fullBlock K c.val, ∀ y, y ∉ X → G.Adj x y → y ∈ fullBlock K c.val)
    (x : {v // v ∉ X}) (hx : x.val ∈ fullBlock K c.val) :
    Nonempty (G.induce (fullBlock K c.val : Set V) ≃g (G.induce {v | v ∉ X}).induce
      {z | (G.induce {v | v ∉ X}).Reachable x z}) := by
  let T := {v // v ∉ X}
  let R := G.induce {v | v ∉ X}
  let B := fullBlock K c.val
  have hcKeep : c.val ∉ X := fun hh => disjoint_left.mp hwhole
    (mem_union_left _ (mem_insert_self _ _)) hh
  let u : T := ⟨c.val,hcKeep⟩
  have hroot : ∀ y : T, R.Reachable u y ↔ y.val ∈ B := by
    intro y
    constructor
    · rintro ⟨p⟩
      have hw : ∀ {a b : T}, R.Walk a b → a.val ∈ B → b.val ∈ B := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons a b d hab q ih => exact fun ha => ih (hclosed a.val ha b.val b.property hab)
      exact hw p (mem_union_left _ (mem_insert_self _ _))
    · intro hy
      have hkeep : ∀ d ∈ closedWithin G K.C c.val, d ∉ X :=
        fun d hd hh => disjoint_left.mp hwhole (mem_union_left _ hd) hh
      have hreach : ∀ d (hd : d ∈ closedWithin G K.C c.val), R.Reachable u ⟨d,hkeep d hd⟩ := by
        intro d hd
        rcases mem_insert.mp hd with he | hd
        · have hh : u = (⟨d,hkeep d (mem_insert.mpr (Or.inl he))⟩ : T) := Subtype.ext he.symm
          rw [← hh]
        · exact SimpleGraph.Adj.reachable (G := R) (mem_filter.mp hd).2
      rcases mem_union.mp hy with hyC | hyP
      · exact hreach y.val hyC
      · obtain ⟨d,hd,hyd⟩ := mem_biUnion.mp hyP
        exact (hreach d hd).trans (show R.Adj ⟨d,hkeep d hd⟩ y from
          K.part_adj d (closedWithin_subset c.property hd) y.val hyd).reachable
  have hux := (hroot x).mpr hx
  have hiff : ∀ y : T, R.Reachable x y ↔ y.val ∈ B := by
    intro y
    exact ⟨fun hy => (hroot y).mp (hux.trans hy),fun hy => hux.symm.trans ((hroot y).mpr hy)⟩
  exact ⟨{
    toEquiv :=
    { toFun := fun z => ⟨⟨z.val,fun hh => disjoint_left.mp hwhole z.property hh⟩,(hiff _).mpr z.property⟩
      invFun := fun z => ⟨z.val.val,(hiff z.val).mp z.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    map_rel_iff' := Iff.rfl }⟩

theorem cubic_final_component_models {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G 3)
    (X : Finset V) (hbase : criticalPurificationDeletion K 0 ⊆ X)
    (hzero : Disjoint (criticalZeroVertices K) X) (hwhole : CriticalWholeBlocks K 0 X)
    (hforbid : ∀ q ∈ criticalCleanOutside K 0, q ∉ X →
      ∀ r ∈ criticalCleanOutside K 0, r ∉ X → ¬ (G.Adj q r ∧ CubicForbiddenPair K q r))
    (hcross : ∀ q ∈ criticalCleanOutside K 0, q ∉ X →
      ∀ z ∈ criticalZeroVertices K, ¬ G.Adj q z) :
    ∀ x : {v // v ∉ X}, CubicIndependentModel ((G.induce {v | v ∉ X}).induce
      {z | (G.induce {v | v ∉ X}).Reachable x z}) := by
  intro x
  by_cases hxZ : x.val ∈ criticalZeroVertices K
  · exact Or.inl (critical_final_zero_models K 0 hK hMax X hbase hzero hcross x hxZ)
  · right
    have hxbase : x.val ∉ criticalPurificationDeletion K 0 := fun hh => x.property (hbase hh)
    have hp := (mem_union.mp ((critical_remaining_vertex_iff K 0 x.val).mp hxbase)).resolve_left hxZ
    obtain ⟨c,hc,hxB⟩ : ∃ c : K.C, CleanCoreAt G K.C (criticalGoodCores K 0) c ∧
        x.val ∈ fullBlock K c.val := by
      rcases mem_union.mp hp with hxC | hxP
      · obtain ⟨hcC,hc⟩ := (critical_clean_cores_mem_iff K 0).mp hxC
        exact ⟨⟨x.val,hcC⟩,hc,mem_union_left _ (mem_insert_self _ _)⟩
      · obtain ⟨c,hc,hxc⟩ := mem_biUnion.mp hxP
        obtain ⟨hcC,hclean⟩ := (critical_clean_cores_mem_iff K 0).mp hc
        exact ⟨⟨c,hcC⟩,hclean,part_subset_fullBlock K c hxc⟩
    have hb := hwhole c hc x.val hxB x.property
    obtain ⟨t,⟨f⟩⟩ := cubic_clean_six_exception_iso K hK c hc
    obtain ⟨e⟩ := retained_fullBlock_component_iso K X c hb
      (cubic_final_positive_closed K hK hMax X hbase hforbid hcross c hc hb) x hxB
    exact ⟨t,⟨f.trans e⟩⟩

theorem cubic_final_deletion_budget {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G 3) (M : Finset (V × V))
    (hM : IsOutsideMatching (cubicForbiddenGraph K) (criticalCleanOutside K 0) M) :
    ((criticalFinalDeletion K 0 M).card:ℝ) ≤ 60*halfDeficit G 0 := by
  have hp := cubic_purification_split_budget K hK hMax
  have hm : ((criticalMatchingBlockDeletion K 0 M).card:ℝ) ≤ 12*M.card := by
    exact_mod_cast critical_matching_block_card K 0 M
  have hb := cubic_forbidden_matching_common_budget K hK M hM
  have hL : 0 ≤ ∑ c ∈ K.C, localLoss 3 0 (K.part c).card (degreeIn G K.C c) :=
    sum_nonneg (fun c hc => localLoss_nonneg 3 0 _ _ (card_pos.mpr (K.part_nonempty c hc))
      (K.local_degree_bound 3 hMax c hc))
  have ht := selectionGap_nonneg K 0
  have hc := critical_cross_deletion_budget K 0 hK hMax
  have hr := halfDeficit_after_deletion G 0 (criticalPurificationDeletion K 0)
  have hstage : ((criticalMatchingStageDeletion K 0 M).card:ℝ) ≤
      (criticalPurificationDeletion K 0).card + (criticalMatchingBlockDeletion K 0 M).card := by
    exact_mod_cast card_union_le (criticalPurificationDeletion K 0) (criticalMatchingBlockDeletion K 0 M)
  have hcard : ((criticalFinalDeletion K 0 M).card:ℝ) ≤
      (criticalMatchingStageDeletion K 0 M).card + (criticalCrossDeletion K 0).card := by
    exact_mod_cast card_union_le (criticalMatchingStageDeletion K 0 M) (criticalCrossDeletion K 0)
  norm_num at hc
  linarith

/-- Improved H.17 from the original graph hypotheses, with actual deletion
and every remaining reachable component explicitly modeled. -/
theorem exists_cubic_independent_model_deletion (G : SimpleGraph V)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G 3) :
    ∃ X : Finset V, (X.card:ℝ) ≤ 60*halfDeficit G 0 ∧
      ∀ x : {v // v ∉ X}, CubicIndependentModel ((G.induce {v | v ∉ X}).induce
        {z | (G.induce {v | v ∉ X}).Reachable x z}) := by
  obtain ⟨K,hK⟩ := exists_least_edge_allocation G hno
  obtain ⟨M,hM,_,hforbid⟩ := exists_cubic_forbidden_matching_deletion K hK hMax
  let X := criticalFinalDeletion K 0 M
  have hbase : criticalPurificationDeletion K 0 ⊆ X :=
    fun _ hh => mem_union_left _ (mem_union_left _ hh)
  have hzero : Disjoint (criticalZeroVertices K) X := Finset.disjoint_union_right.mpr
    ⟨critical_matching_zero_preserved K 0 M,critical_cross_zero_preserved K 0⟩
  have hwhole : CriticalWholeBlocks K 0 X := by
    intro c hc x hx hxkeep
    have hxM : x ∉ criticalMatchingStageDeletion K 0 M := fun hh => hxkeep (mem_union_left _ hh)
    have hxC : x ∉ criticalCrossDeletion K 0 := fun hh => hxkeep (mem_union_right _ hh)
    have hm := critical_matching_whole_block_retained K 0 M c hc hx hxM
    have hc' : Disjoint (fullBlock K c.val) (criticalCrossDeletion K 0) := by
      rcases critical_cross_blocks_whole K 0 c hc with hall | hdis
      · exact (hxC (hall hx)).elim
      · exact hdis
    exact Finset.disjoint_union_right.mpr ⟨hm,hc'⟩
  refine ⟨X,cubic_final_deletion_budget K hK hMax M hM,?_⟩
  apply cubic_final_component_models K hK hMax X hbase hzero hwhole
  · intro q hq hqkeep r hr hrkeep
    exact hforbid q hq (fun hh => hqkeep (mem_union_left _ hh)) r hr (fun hh => hrkeep (mem_union_left _ hh))
  · intro q hq hqkeep z hz
    exact critical_cross_remaining_separated K 0 hq (fun hh => hqkeep (mem_union_right _ hh)) hz

theorem near_half_cubic_independent_model_deletion (G : SimpleGraph V)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G 3)
    (ε : ℝ) (hnear : (1/2-ε)*(Fintype.card V:ℝ) ≤ gammaK G 0) :
    ∃ X : Finset V, (X.card:ℝ) ≤ 60*ε*Fintype.card V ∧
      ∀ x : {v // v ∉ X}, CubicIndependentModel ((G.induce {v | v ∉ X}).induce
        {z | (G.induce {v | v ∉ X}).Reachable x z}) := by
  obtain ⟨X,hX,hm⟩ := exists_cubic_independent_model_deletion G hno hMax
  refine ⟨X,?_,hm⟩
  unfold halfDeficit at hX
  nlinarith

end DirectionA
