import DirectionA.EndpointSelectionRigidity

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def criticalZeroCore {G : SimpleGraph V} (K : Allocation G) : Finset V :=
  K.C.filter fun v => (K.part v).card = 1

noncomputable def criticalPositiveCore {G : SimpleGraph V} (K : Allocation G) : Finset V :=
  K.C.filter fun v => (K.part v).card = 2

theorem critical_core_types {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) :
    ∀ v ∈ K.C, ((K.part v).card = 1 ∧ degreeIn G K.C v = 0) ∨
      ((K.part v).card = 2 ∧ degreeIn G K.C v = 2*k+1) := by
  intro v hv
  rcases half_least_edge_core_types K hK (2*k+3) k (by omega) hMax heq v hv with h | ⟨ha,hd,_⟩
  · exact Or.inl h
  · exact Or.inr ⟨ha,hd⟩

theorem critical_core_partition {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) :
    criticalZeroCore K ∪ criticalPositiveCore K = K.C ∧
      Disjoint (criticalZeroCore K) (criticalPositiveCore K) := by
  classical
  constructor
  · ext v
    simp only [criticalZeroCore,criticalPositiveCore,mem_union,mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hv
      rcases critical_core_types K hK k hMax heq v hv with ⟨ha,_⟩ | ⟨ha,_⟩
      · exact Or.inl ⟨hv,ha⟩
      · exact Or.inr ⟨hv,ha⟩
  · apply disjoint_left.mpr
    intro v hz hs
    have h1 := (mem_filter.mp hz).2
    have h2 := (mem_filter.mp hs).2
    omega

theorem critical_core_edge_types {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2)
    {u v : V} (hu : u ∈ K.C) (hv : v ∈ K.C) (h : G.Adj u v) :
    ((K.part u).card = 2 ∧ degreeIn G K.C u = 2*k+1) ∧
      ((K.part v).card = 2 ∧ degreeIn G K.C v = 2*k+1) := by
  classical
  have hdu : 0 < degreeIn G K.C u := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,h⟩⟩
  have hdv : 0 < degreeIn G K.C v := card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,h.symm⟩⟩
  constructor
  · rcases critical_core_types K hK k hMax heq u hu with ⟨_,hd⟩ | hh
    · omega
    · exact hh
  · rcases critical_core_types K hK k hMax heq v hv with ⟨_,hd⟩ | hh
    · omega
    · exact hh

theorem critical_core_twin_edges {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) : TwinEdges G K.C := by
  have hz : deficit G (2*k+3) k = 0 := by
    rw [deficit_eq_half (2*k+3) k (by omega),halfDeficit,heq]
    ring
  have hb := (equality_budget_rigidity K (2*k+3) k hMax hz).1
  change allocationBeta K k - allocationMean K k = 0 at hb
  have ht := sub_eq_zero.mp hb
  intro u hu v hv hadj
  obtain ⟨⟨hau,hdu⟩,⟨hav,hdv⟩⟩ := critical_core_edge_types K hK k hMax heq hu hv hadj
  exact (selection_edge_rigidity_at G K.C k (fun v => (K.part v).card-(1:ℝ)) ht hu hv hadj
    (by norm_num [hau]) (by norm_num [hav]) (by omega) (by omega)).1

theorem critical_positive_type {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) {v : V}
    (hv : v ∈ criticalPositiveCore K) : degreeIn G K.C v = 2*k+1 := by
  classical
  obtain ⟨hvC,ha⟩ := mem_filter.mp hv
  rcases critical_core_types K hK k hMax heq v hvC with ⟨hh,_⟩ | ⟨_,hd⟩
  · omega
  · exact hd

theorem critical_positive_block {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) {v : V}
    (hv : v ∈ criticalPositiveCore K) :
    (closedWithin G K.C v).card = 2*k+2 ∧ closedWithin G K.C v ⊆ criticalPositiveCore K ∧
      ∀ x ∈ closedWithin G K.C v, ∀ y ∈ closedWithin G K.C v, x ≠ y → G.Adj x y := by
  classical
  have ht := critical_core_twin_edges K hK k hMax heq
  have hvC := (mem_filter.mp hv).1
  refine ⟨?_,?_,block_clique ht hvC⟩
  · rw [card_closedWithin,critical_positive_type K hK k hMax heq hv]
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hv
    · obtain ⟨hxC,hvx⟩ := mem_filter.mp hx
      have hh := (critical_core_edge_types K hK k hMax heq hvC hxC hvx).2.1
      exact mem_filter.mpr ⟨hxC,hh⟩

theorem critical_positive_private {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) {v : V}
    (hv : v ∈ criticalPositiveCore K) : externalPrivateNeighbors G K.C v = K.part v := by
  classical
  obtain ⟨hvC,ha⟩ := mem_filter.mp hv
  exact least_edge_allocation_two_part_private K hK hvC
    (by rw [critical_positive_type K hK k hMax heq hv]; omega) ha

theorem critical_positive_saturated {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) {v : V}
    (hv : v ∈ criticalPositiveCore K) :
    neighbors G univ v = neighbors G K.C v ∪ K.part v := by
  classical
  apply saturated_neighbors K (2*k+3) hMax (mem_filter.mp hv).1
  rw [critical_positive_type K hK k hMax heq hv,(mem_filter.mp hv).2]

end DirectionA
