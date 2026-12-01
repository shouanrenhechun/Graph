import DirectionA.MinimumCoreMatching

namespace DirectionA
open Finset ForestBipartite DominationTransfer
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Any actual dominating core with a saturating external matching admits
an allocation whose core is exactly the prescribed set. -/
theorem allocation_of_core_matching (G : SimpleGraph V) {C : Finset V} (hdom : Dominates G C)
    (f : C → V) (hinj : Function.Injective f) (hf : ∀ c : C, f c ∉ C ∧ G.Adj c.val (f c)) :
    ∃ K : Allocation G, K.C = C := by
  classical
  let Q := (univ : Finset V) \ C
  have hQ (c : C) : f c ∈ Q := mem_sdiff.mpr ⟨mem_univ _, (hf c).1⟩
  let g : Q → C := fun q => if h : ∃ c : C, f c = q.val then Classical.choose h
    else ⟨Classical.choose (hdom q.val (mem_sdiff.mp q.property).2),
      (Classical.choose_spec (hdom q.val (mem_sdiff.mp q.property).2)).1⟩
  have hg (q : Q) : G.Adj (g q).val q.val := by
    by_cases h : ∃ c : C, f c = q.val
    · simp only [g, dite_eq_left h]
      exact (congrArg (fun y => G.Adj (Classical.choose h).val y) (Classical.choose_spec h)).mp
        (hf (Classical.choose h)).2
    · simp only [g, dite_eq_right h]
      exact (Classical.choose_spec (hdom q.val (mem_sdiff.mp q.property).2)).2
  have hgf (c : C) : g ⟨f c, hQ c⟩ = c := by
    have hh : ∃ d : C, f d = f c := ⟨c, rfl⟩
    simp only [g, dite_eq_left hh]
    exact hinj (Classical.choose_spec hh)
  let owner : V → V := fun q => if hq : q ∈ Q then (g ⟨q, hq⟩).val else q
  have howner (q : V) (hq : q ∈ Q) : owner q ∈ C ∧ G.Adj (owner q) q := by
    simpa only [owner, dite_eq_left hq] using And.intro (g ⟨q, hq⟩).property (hg ⟨q, hq⟩)
  have hownerf (c : C) : owner (f c) = c.val := by
    simp only [owner, dite_eq_left (hQ c), hgf c]
  let P : V → Finset V := fun c => Q.filter fun q => owner q = c
  refine ⟨⟨C, Q, P, ?_, ?_, hdom, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · exact disjoint_sdiff_self_right
  · ext v; simp [Q]
  · intro c hc
    exact ⟨f ⟨c, hc⟩, mem_filter.mpr ⟨hQ ⟨c, hc⟩, hownerf ⟨c, hc⟩⟩⟩
  · intro c hc
    exact filter_subset _ _
  · intro c hc q hq
    obtain ⟨hqQ, he⟩ := mem_filter.mp hq
    simpa only [he] using (howner q hqQ).2
  · intro c hc d hd hcd
    apply disjoint_left.mpr
    intro q hqc hqd
    exact hcd ((mem_filter.mp hqc).2.symm.trans (mem_filter.mp hqd).2)
  · ext q
    constructor
    · intro hq
      obtain ⟨c, hc, hqc⟩ := mem_biUnion.mp hq
      exact (mem_filter.mp hqc).1
    · intro hq
      exact mem_biUnion.mpr ⟨owner q, (howner q hq).1, mem_filter.mpr ⟨hq, rfl⟩⟩

theorem allocation_of_minimum_core (G : SimpleGraph V) (hno : NoIsolates G)
    {C : Finset V} (hC : IsMinimumDominatingCore G C) : ∃ K : Allocation G, K.C = C := by
  obtain ⟨f, hf, ha⟩ := minimum_core_external_matching G hno hC
  exact allocation_of_core_matching G hC.1 f hf ha

theorem exists_least_edge_allocation (G : SimpleGraph V) (hno : NoIsolates G) :
    ∃ K : Allocation G, IsLeastEdgeMinimumCore G K.C := by
  obtain ⟨C, hC⟩ := exists_least_edge_minimum_core G
  obtain ⟨K, hKC⟩ := allocation_of_minimum_core G hno hC.1
  refine ⟨K, ?_⟩
  rw [hKC]
  exact hC

/-- External private neighbors are forced into their unique owner's part
in every allocation, rather than merely in one chosen assignment. -/
theorem externalPrivate_subset_part {G : SimpleGraph V} (K : Allocation G) (v : V) :
    externalPrivateNeighbors G K.C v ⊆ K.part v := by
  intro q hq
  obtain ⟨hqC, hvq, hu⟩ := (mem_externalPrivateNeighbors G K.C v q).mp hq
  have hqCQ : q ∈ K.C ∪ K.Q := by rw [K.union_eq]; exact mem_univ _
  have hqQ := (mem_union.mp hqCQ).resolve_left hqC
  obtain ⟨c, hc, hqc⟩ := exists_part_owner K hqQ
  have he := hu c hc (K.part_adj c hc q hqc)
  simpa only [he] using hqc

theorem least_edge_allocation_nonisolated_parts {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) {v : V} (hv : v ∈ K.C) (hd : 0 < degreeIn G K.C v) :
    2 ≤ (K.part v).card := by
  classical
  obtain ⟨w, hw⟩ := card_pos.mp hd
  obtain ⟨hwC, hvw⟩ := mem_filter.mp hw
  exact (least_edge_core_two_private G hK hv hwC hvw).trans (card_le_card (externalPrivate_subset_part K v))

theorem least_edge_allocation_one_part_isolated {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) {v : V} (hv : v ∈ K.C) (ha : (K.part v).card = 1) :
    degreeIn G K.C v = 0 := by
  by_contra hn
  have hh := least_edge_allocation_nonisolated_parts K hK hv (Nat.pos_of_ne_zero hn)
  omega

theorem least_edge_allocation_two_part_private {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) {v : V} (hv : v ∈ K.C)
    (hd : 0 < degreeIn G K.C v) (ha : (K.part v).card = 2) :
    externalPrivateNeighbors G K.C v = K.part v := by
  classical
  obtain ⟨w, hw⟩ := card_pos.mp hd
  obtain ⟨hwC, hvw⟩ := mem_filter.mp hw
  apply eq_of_subset_of_card_le (externalPrivate_subset_part K v)
  rw [ha]
  exact least_edge_core_two_private G hK hv hwC hvw

end DirectionA
