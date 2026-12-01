import DirectionA.MatchingCoronaBlocks

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem matchingStage_block_reachable_iff {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hΔ : MaxDegreeLE G Δ) (M : Finset (V × V))
    (hR : ∀ e ∈ M, e.1 ∈ remainingOutside K Δ k ∧ e.2 ∈ remainingOutside K Δ k)
    (hmax : ∀ x ∈ remainingOutside K Δ k, ∀ y ∈ remainingOutside K Δ k,
      G.Adj x y → x ∈ matchingEndpoints M ∨ y ∈ matchingEndpoints M)
    {u : K.C} (hc : CleanCoreAt G K.C (goodCores K Δ k) u)
    (hwhole : Disjoint (fullBlock K u.val) (matchingStageDeletion K Δ k M))
    (huKeep : u.val ∉ matchingStageDeletion K Δ k M)
    (x : {v // v ∉ matchingStageDeletion K Δ k M}) :
    (G.induce {v | v ∉ matchingStageDeletion K Δ k M}).Reachable ⟨u.val, huKeep⟩ x ↔
      x.val ∈ fullBlock K u.val := by
  classical
  let T := {v // v ∉ matchingStageDeletion K Δ k M}
  let H := G.induce {v | v ∉ matchingStageDeletion K Δ k M}
  have hn := matchingStage_block_no_escape K Δ k hΔ M hR hmax hc hwhole
  constructor
  · rintro ⟨p⟩
    have hw : ∀ {a b : T}, H.Walk a b → a.val ∈ fullBlock K u.val → b.val ∈ fullBlock K u.val := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a b c hab q ih =>
        intro ha
        exact ih (hn a.val ha b.val b.property hab)
    exact hw p (mem_union_left _ (mem_insert_self _ _))
  · intro hx
    have hcoreKeep : ∀ c ∈ closedWithin G K.C u.val, c ∉ matchingStageDeletion K Δ k M := by
      intro c hcC hh
      exact disjoint_left.mp hwhole (mem_union_left _ hcC) hh
    have hcoreReach : ∀ (c) (hcC : c ∈ closedWithin G K.C u.val),
        H.Reachable ⟨u.val, huKeep⟩ ⟨c, hcoreKeep c hcC⟩ := by
      intro c hcC
      rcases mem_insert.mp hcC with he | hcC
      · have hh : (⟨u.val, huKeep⟩ : T) = ⟨c, hcoreKeep c (mem_insert.mpr (Or.inl he))⟩ := Subtype.ext he.symm
        rw [← hh]
      · exact SimpleGraph.Adj.reachable (G := H) (mem_filter.mp hcC).2
    rcases mem_union.mp hx with hxC | hxP
    · exact hcoreReach x.val hxC
    · obtain ⟨c, hcC, hxc⟩ := mem_biUnion.mp hxP
      have ha : H.Adj (⟨c, hcoreKeep c hcC⟩ : T) x := K.part_adj c (closedWithin_subset u.property hcC) x.val hxc
      exact (hcoreReach c hcC).trans ha.reachable

/-- Every actual connected component of the remaining induced graph is
explicitly isomorphic to an optimal complete-core corona. The statement
uses actual reachability and graph isomorphisms, not a target-family axiom. -/
theorem matchingStage_actual_component_corona {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hΔ : MaxDegreeLE G Δ) (M : Finset (V × V))
    (hR : ∀ e ∈ M, e.1 ∈ remainingOutside K Δ k ∧ e.2 ∈ remainingOutside K Δ k)
    (hmax : ∀ x ∈ remainingOutside K Δ k, ∀ y ∈ remainingOutside K Δ k,
      G.Adj x y → x ∈ matchingEndpoints M ∨ y ∈ matchingEndpoints M)
    (x : {v // v ∉ matchingStageDeletion K Δ k M}) :
    ∃ m a : ℕ, a ∈ optimalParameters Δ k ∧ m + a = Δ + 1 ∧
      Nonempty (corona m a ≃g
        (G.induce {v | v ∉ matchingStageDeletion K Δ k M}).induce
          {y | (G.induce {v | v ∉ matchingStageDeletion K Δ k M}).Reachable x y}) := by
  classical
  obtain ⟨c, hc, hxB, hwhole⟩ := matchingStage_remaining_fullBlock K Δ k M x.property
  let B := fullBlock K c.val
  let T := {v // v ∉ matchingStageDeletion K Δ k M}
  let H := G.induce {v | v ∉ matchingStageDeletion K Δ k M}
  have hcKeep : c.val ∉ matchingStageDeletion K Δ k M :=
    fun hh => disjoint_left.mp hwhole (mem_union_left _ (mem_insert_self _ _)) hh
  let r : T := ⟨c.val, hcKeep⟩
  have hroot (y : T) : H.Reachable r y ↔ y.val ∈ B :=
    matchingStage_block_reachable_iff K Δ k hΔ M hR hmax hc hwhole hcKeep y
  have hrx : H.Reachable r x := (hroot x).mpr hxB
  have hiff (y : T) : H.Reachable x y ↔ y.val ∈ B := by
    constructor
    · intro hy; exact (hroot y).mp (hrx.trans hy)
    · intro hy; exact hrx.symm.trans ((hroot y).mpr hy)
  let e₂ : G.induce (B : Set V) ≃g H.induce {y | H.Reachable x y} :=
    { toEquiv :=
      { toFun := fun z => ⟨⟨z.val, fun hh => disjoint_left.mp hwhole z.property hh⟩,
          (hiff _).mpr z.property⟩
        invFun := fun z => ⟨z.val.val, (hiff z.val).mp z.property⟩
        left_inv := by intro z; rfl
        right_inv := by intro z; rfl }
      map_rel_iff' := by intro z w; rfl }
  obtain ⟨e₁⟩ := matchingStage_corona_block_iso K Δ k hΔ M hR hmax hc hwhole
  have hg := (mem_goodCores K Δ k c.val).mp (hc.1 c (SimpleGraph.Reachable.refl c))
  refine ⟨(closedWithin G K.C c.val).card, (K.part c.val).card, hg.2.1, ?_, ⟨e₁.trans e₂⟩⟩
  rw [card_closedWithin]
  omega

theorem exists_matching_corona_deletion {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hΔ : MaxDegreeLE G Δ) :
    ∃ M : Finset (V × V), IsOutsideMatching G (remainingOutside K Δ k) M ∧
      ∀ x : {v // v ∉ matchingStageDeletion K Δ k M},
        ∃ m a : ℕ, a ∈ optimalParameters Δ k ∧ m + a = Δ + 1 ∧
          Nonempty (corona m a ≃g
            (G.induce {v | v ∉ matchingStageDeletion K Δ k M}).induce
              {y | (G.induce {v | v ∉ matchingStageDeletion K Δ k M}).Reachable x y}) := by
  obtain ⟨M, hM, hmax⟩ := exists_maximal_outside_matching G (remainingOutside K Δ k)
  refine ⟨M, hM, ?_⟩
  intro x
  exact matchingStage_actual_component_corona K Δ k hΔ M
    (fun e he => ⟨(hM.2 e he).1, (hM.2 e he).2.1⟩) hmax x

/-- A concrete deterministic deletion certificate: the actual remaining
components are optimal coronas, and the size bound explicitly retains
the matching cardinality that the random-average argument must still pay. -/
theorem exists_corona_deletion_with_matching_cost {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ) :
    ∃ M : Finset (V × V), IsOutsideMatching G (remainingOutside K Δ k) M ∧
      (((matchingStageDeletion K Δ k M).card : ℝ) ≤
        (∑ b ∈ badCores K Δ k, (((K.part b).card : ℝ) + 1 +
          (goodSizeCap Δ k : ℝ) * goodDegreeBound Δ k * degreeIn G K.C b +
          (maximumGoodBlockSize Δ k : ℝ) * ((Δ : ℝ) - degreeIn G K.C b - (K.part b).card))) +
        32 * (Δ : ℝ)^6 * selectionGap K k + 2 * maximumGoodBlockSize Δ k * M.card) ∧
      ∀ x : {v // v ∉ matchingStageDeletion K Δ k M},
        ∃ m a : ℕ, a ∈ optimalParameters Δ k ∧ m + a = Δ + 1 ∧
          Nonempty (corona m a ≃g
            (G.induce {v | v ∉ matchingStageDeletion K Δ k M}).induce
              {y | (G.induce {v | v ∉ matchingStageDeletion K Δ k M}).Reachable x y}) := by
  obtain ⟨M, hM, hcomponents⟩ := exists_matching_corona_deletion K Δ k hΔ
  exact ⟨M, hM, matching_stage_deletion_bound K Δ k hlarge hΔ M, hcomponents⟩

end DirectionA
