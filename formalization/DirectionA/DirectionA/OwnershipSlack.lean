import DirectionA.StructuralCoreStage

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def extraOutside {G : SimpleGraph V} (K : Allocation G) (b : V) : Finset V :=
  neighbors G K.Q b \ K.part b

theorem extraOutside_subset_Q {G : SimpleGraph V} (K : Allocation G) (b : V) : extraOutside K b ⊆ K.Q := by
  classical
  intro q hq
  exact (mem_filter.mp (mem_sdiff.mp hq).1).1

theorem extraOutside_card_bound {G : SimpleGraph V} (K : Allocation G) (Δ : ℕ)
    (hΔ : MaxDegreeLE G Δ) {b : V} (hb : b ∈ K.C) :
    (extraOutside K b).card ≤ Δ - degreeIn G K.C b - (K.part b).card := by
  classical
  let T := neighbors G K.C b ∪ K.part b
  have hd : Disjoint (neighbors G K.C b) (K.part b) :=
    Disjoint.mono (filter_subset _ _) (K.part_subset b hb) K.disjoint
  have hT : T ⊆ neighbors G univ b := by
    intro q hq
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hq with hq | hq
    · exact (mem_filter.mp hq).2
    · exact K.part_adj b hb q hq
  have hsub : extraOutside K b ⊆ neighbors G univ b \ T := by
    intro q hq
    have hqN := (mem_sdiff.mp hq).1
    have hqQ := (mem_filter.mp hqN).1
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hqN).2⟩, ?_⟩
    intro hh
    rcases mem_union.mp hh with hc | hp
    · exact disjoint_left.mp K.disjoint (mem_filter.mp hc).1 hqQ
    · exact (mem_sdiff.mp hq).2 hp
  have hc := card_le_card hsub
  rw [card_sdiff_of_subset hT] at hc
  have ht : T.card = degreeIn G K.C b + (K.part b).card := card_union_of_disjoint hd
  rw [ht] at hc
  have hm := hΔ b
  change (neighbors G univ b).card ≤ Δ at hm
  omega

theorem foreign_part_mem_extraOutside {G : SimpleGraph V} (K : Allocation G) {c b q : V}
    (hc : c ∈ K.C) (hb : b ∈ K.C) (hq : q ∈ K.part c) (hbc : b ≠ c) (ha : G.Adj b q) :
    q ∈ extraOutside K b := by
  classical
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨K.part_subset c hc hq, ha⟩, ?_⟩
  intro hqb
  exact disjoint_left.mp (K.part_disjoint b hb c hc hbc) hqb hq

/-- A good saturated core cannot have a neighbour assigned to another core. -/
theorem foreign_core_is_bad {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hΔ : MaxDegreeLE G Δ) {c b q : V} (hc : c ∈ K.C) (hb : b ∈ K.C)
    (hq : q ∈ K.part c) (hbc : b ≠ c) (ha : G.Adj b q) : b ∈ badCores K Δ k := by
  classical
  by_contra hn
  have hg : b ∈ goodCores K Δ k := mem_sdiff.mpr ⟨hb, hn⟩
  have hs := ((mem_goodCores K Δ k b).mp hg).2.2
  have hqN : q ∈ neighbors G univ b := mem_filter.mpr ⟨mem_univ _, ha⟩
  rw [saturated_neighbors K Δ hΔ hb hs] at hqN
  rcases mem_union.mp hqN with hqC | hqB
  · exact disjoint_left.mp K.disjoint (mem_filter.mp hqC).1 (K.part_subset c hc hq)
  · exact disjoint_left.mp (K.part_disjoint b hb c hc hbc) hqB hq

theorem exists_part_owner {G : SimpleGraph V} (K : Allocation G) {q : V} (hq : q ∈ K.Q) :
    ∃ c ∈ K.C, q ∈ K.part c := by
  classical
  rw [← K.cover] at hq
  exact mem_biUnion.mp hq

noncomputable def partOwner {G : SimpleGraph V} (K : Allocation G) (q : K.Q) : K.C :=
  ⟨Classical.choose (exists_part_owner K q.property),
    (Classical.choose_spec (exists_part_owner K q.property)).1⟩

theorem partOwner_mem {G : SimpleGraph V} (K : Allocation G) (q : K.Q) : q.val ∈ K.part (partOwner K q).val :=
  (Classical.choose_spec (exists_part_owner K q.property)).2

theorem partOwner_eq {G : SimpleGraph V} (K : Allocation G) {c q : V} (hc : c ∈ K.C)
    (hq : q ∈ K.part c) : (partOwner K ⟨q, K.part_subset c hc hq⟩).val = c := by
  classical
  by_contra hn
  exact disjoint_left.mp (K.part_disjoint _ (partOwner K _).property c hc hn) (partOwner_mem K _) hq

end DirectionA
