import DirectionA.CleanCoreClassification

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def coreBoundary (G : SimpleGraph V) (C B : Finset V) : Finset V :=
  B.biUnion (neighbors G C)

noncomputable def coreNearTwo (G : SimpleGraph V) (C B : Finset V) : Finset V :=
  B ∪ coreBoundary G C B ∪ coreBoundary G C (coreBoundary G C B)

theorem mem_coreNearTwo (G : SimpleGraph V) (C B : Finset V) (x : V) :
    x ∈ coreNearTwo G C B ↔ x ∈ B ∨ x ∈ coreBoundary G C B ∨
      x ∈ coreBoundary G C (coreBoundary G C B) := by
  classical simp only [coreNearTwo, mem_union, or_assoc]

theorem far_neighbors_good (G : SimpleGraph V) (C S : Finset V) (hS : S ⊆ C) {u : V}
    (hu : u ∈ S) (hfar : u ∉ coreNearTwo G C (C \ S)) : neighbors G C u ⊆ S := by
  classical
  intro x hx
  by_contra hxn
  have hxB : x ∈ C \ S := mem_sdiff.mpr ⟨(mem_filter.mp hx).1, hxn⟩
  have huN : u ∈ neighbors G C x := mem_filter.mpr ⟨hS hu, (mem_filter.mp hx).2.symm⟩
  apply hfar
  exact (mem_coreNearTwo G C (C \ S) u).mpr (Or.inr (Or.inl (mem_biUnion.mpr ⟨x, hxB, huN⟩)))

theorem far_neighbor_closed_good (G : SimpleGraph V) (C S : Finset V) (hS : S ⊆ C) {u : V}
    (hu : u ∈ S) (hfar : u ∉ coreNearTwo G C (C \ S)) :
    ∀ v ∈ neighbors G C u, closedWithin G C v ⊆ S := by
  classical
  intro v hv x hx
  rcases mem_insert.mp hx with hxv | hx
  · subst x
    exact far_neighbors_good G C S hS hu hfar hv
  · by_contra hxn
    have hxB : x ∈ C \ S := mem_sdiff.mpr ⟨(mem_filter.mp hx).1, hxn⟩
    have hvN : v ∈ neighbors G C x := mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hx).2.symm⟩
    have hvB : v ∈ coreBoundary G C (C \ S) := mem_biUnion.mpr ⟨x, hxB, hvN⟩
    have huN : u ∈ neighbors G C v := mem_filter.mpr ⟨hS hu, (mem_filter.mp hv).2.symm⟩
    apply hfar
    exact (mem_coreNearTwo G C (C \ S) u).mpr (Or.inr (Or.inr (mem_biUnion.mpr ⟨v, hvB, huN⟩)))

theorem far_closed_good (G : SimpleGraph V) (C S : Finset V) (hS : S ⊆ C) {u : V}
    (hu : u ∈ S) (hfar : u ∉ coreNearTwo G C (C \ S)) : closedWithin G C u ⊆ S :=
  insert_subset hu (far_neighbors_good G C S hS hu hfar)

theorem far_swapBlock_good (G : SimpleGraph V) (C S : Finset V) (hS : S ⊆ C) {u v : V}
    (hu : u ∈ S) (hfar : u ∉ coreNearTwo G C (C \ S)) (hv : v ∈ neighbors G C u) :
    swapBlock G C u v ⊆ S := by
  have hNu := far_neighbors_good G C S hS hu hfar
  have hNv := far_neighbor_closed_good G C S hS hu hfar v hv
  exact insert_subset hu (insert_subset (hNu hv) (union_subset hNu (fun x hx => hNv (mem_insert_of_mem hx))))

noncomputable def eligibleDefectEdges (G : SimpleGraph V) (C S : Finset V) : Finset (V × V) := by
  classical exact (C ×ˢ C).filter fun e => G.Adj e.1 e.2 ∧
    closedWithin G C e.1 ≠ closedWithin G C e.2 ∧ swapBlock G C e.1 e.2 ⊆ S

theorem mem_eligibleDefectEdges (G : SimpleGraph V) (C S : Finset V) (e : V × V) :
    e ∈ eligibleDefectEdges G C S ↔ e.1 ∈ C ∧ e.2 ∈ C ∧ G.Adj e.1 e.2 ∧
      closedWithin G C e.1 ≠ closedWithin G C e.2 ∧ swapBlock G C e.1 e.2 ⊆ S := by
  classical simp only [eligibleDefectEdges, mem_filter, mem_product, and_assoc]

theorem nonclean_far_candidate (G : SimpleGraph V) (C S : Finset V) (hS : S ⊆ C) {u : V}
    (hu : u ∈ nonCleanGood G C S) (hfar : u ∉ coreNearTwo G C (C \ S)) :
    u ∈ candidateEndpoints (eligibleDefectEdges G C S) Prod.fst Prod.snd := by
  classical
  obtain ⟨huS, hn⟩ := mem_filter.mp hu
  have huC := hS huS
  have hn' : ¬ CleanCoreAt G C S ⟨u, huC⟩ := fun hh => hn ⟨huC, hh⟩
  obtain ⟨v, hv, hne⟩ := nonclean_has_nontwin_neighbor G C S huC (far_closed_good G C S hS huS hfar) hn'
  have he : (u, v) ∈ eligibleDefectEdges G C S := (mem_eligibleDefectEdges G C S (u, v)).mpr
    ⟨huC, (mem_filter.mp hv).1, (mem_filter.mp hv).2, hne, far_swapBlock_good G C S hS huS hfar hv⟩
  exact mem_biUnion.mpr ⟨(u, v), he, mem_insert_self _ _⟩

noncomputable def nearBadGood (G : SimpleGraph V) (C S : Finset V) : Finset V :=
  S ∩ coreNearTwo G C (C \ S)

/-- Every original non-clean good component vertex is either within two
core steps of a bad vertex or an endpoint of an eligible defect edge. -/
theorem nonCleanGood_cover (G : SimpleGraph V) (C S : Finset V) (hS : S ⊆ C) :
    nonCleanGood G C S ⊆ nearBadGood G C S ∪
      candidateEndpoints (eligibleDefectEdges G C S) Prod.fst Prod.snd := by
  classical
  intro u hu
  by_cases hn : u ∈ coreNearTwo G C (C \ S)
  · exact mem_union_left _ (mem_inter.mpr ⟨(mem_filter.mp hu).1, hn⟩)
  · exact mem_union_right _ (nonclean_far_candidate G C S hS hu hn)

end DirectionA
