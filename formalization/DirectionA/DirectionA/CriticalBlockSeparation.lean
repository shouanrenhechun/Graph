import DirectionA.CriticalZeroSeparation
import DirectionA.CriticalExternalEdges

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Even for k=0, each positive core clique together with all its assigned
private points is a whole original-graph component. Cross edges inside it remain possible. -/
theorem critical_fullBlock_no_escape {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) {u : V}
    (hu : u ∈ criticalPositiveCore K) :
    ∀ x ∈ fullBlock K u, ∀ y, G.Adj x y → y ∈ fullBlock K u := by
  have ht := critical_core_twin_edges K hK k hMax heq
  have hb := critical_positive_block K hK k hMax heq hu
  have huC := (mem_filter.mp hu).1
  intro x hx y hxy
  rcases mem_union.mp hx with hxB | hxP
  · have hxS := hb.2.1 hxB
    have hn : y ∈ neighbors G univ x := mem_filter.mpr ⟨mem_univ _,hxy⟩
    rw [critical_positive_saturated K hK k hMax heq hxS] at hn
    rcases mem_union.mp hn with hyC | hyP
    · have hyB : y ∈ closedWithin G K.C x := mem_insert_of_mem hyC
      rw [(block_member_same ht huC hxB).2] at hyB
      exact mem_union_left _ hyB
    · exact mem_union_right _ (mem_biUnion.mpr ⟨x,hxB,hyP⟩)
  · obtain ⟨c,hcB,hxc⟩ := mem_biUnion.mp hxP
    have hcS := hb.2.1 hcB
    have hp : x ∈ externalPrivateNeighbors G K.C c :=
      (critical_positive_private K hK k hMax heq hcS).symm ▸ hxc
    have hpriv := ((mem_externalPrivateNeighbors G K.C c x).mp hp).2.2
    have hyCQ : y ∈ K.C ∪ K.Q := by rw [K.union_eq]; exact mem_univ _
    rcases mem_union.mp hyCQ with hyC | hyQ
    · have he := hpriv y hyC hxy.symm
      exact mem_union_left _ (he.symm ▸ hcB)
    · obtain ⟨d,hd,hyd⟩ := exists_part_owner K hyQ
      have hp : d ∈ criticalZeroCore K ∪ criticalPositiveCore K := by
        rw [(critical_core_partition K hK k hMax heq).1]; exact hd
      rcases mem_union.mp hp with hdZ | hdS
      · have hyW : y ∈ criticalZeroVertices K := mem_union_right _ (mem_biUnion.mpr ⟨d,hdZ,hyd⟩)
        exact (critical_positive_external_avoids_zero K hK k hMax heq c hcS x hxc y hyW hxy).elim
      · by_cases hdB : d ∈ closedWithin G K.C u
        · exact mem_union_right _ (mem_biUnion.mpr ⟨d,hdB,hyd⟩)
        · have hne : closedWithin G K.C c ≠ closedWithin G K.C d := by
            intro he
            have hdSelf : d ∈ closedWithin G K.C d := mem_insert_self _ _
            have hdC : d ∈ closedWithin G K.C c := he.symm ▸ hdSelf
            exact hdB ((block_member_same ht huC hcB).2 ▸ hdC)
          exact (critical_different_blocks_no_external_edge K hK k hMax heq hcS hdS hne x hxc y hyd hxy).elim

theorem critical_fullBlock_reachable_iff {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) {u : V}
    (hu : u ∈ criticalPositiveCore K) (x : V) :
    G.Reachable u x ↔ x ∈ fullBlock K u := by
  constructor
  · rintro ⟨p⟩
    have hw : ∀ {a b : V}, G.Walk a b → a ∈ fullBlock K u → b ∈ fullBlock K u := by
      intro a b q
      induction q with
      | nil => exact id
      | cons h q ih => exact fun ha => ih (critical_fullBlock_no_escape K hK k hMax heq hu _ ha _ h)
    exact hw p (mem_union_left _ (mem_insert_self _ _))
  · intro hx
    have hcore : ∀ c ∈ closedWithin G K.C u, G.Reachable u c := by
      intro c hc
      rcases mem_insert.mp hc with hc | hc
      · exact hc.symm ▸ SimpleGraph.Reachable.refl u
      · exact (mem_filter.mp hc).2.reachable
    rcases mem_union.mp hx with hxB | hxP
    · exact hcore x hxB
    · obtain ⟨c,hc,hxc⟩ := mem_biUnion.mp hxP
      exact (hcore c hc).trans (K.part_adj c (closedWithin_subset (mem_filter.mp hu).1 hc) x hxc).reachable

theorem critical_fullBlock_card {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) {u : V}
    (hu : u ∈ criticalPositiveCore K) : (fullBlock K u).card = 3*(2*k+2) := by
  have hb := critical_positive_block K hK k hMax heq hu
  rw [fullBlock,allocation_block_card K _ (closedWithin_subset (mem_filter.mp hu).1)]
  have hs : (∑ v ∈ closedWithin G K.C u, ((K.part v).card+1)) =
      ∑ _v ∈ closedWithin G K.C u, (3 : ℕ) := by
    apply sum_congr rfl
    intro v hv
    rw [(mem_filter.mp (hb.2.1 hv)).2]
  rw [hs]
  simp [hb.1,Nat.mul_comm]

end DirectionA
