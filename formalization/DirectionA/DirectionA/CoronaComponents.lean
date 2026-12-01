import DirectionA.EqualityClassification

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def fullBlock {G : SimpleGraph V} (K : Allocation G) (u : V) : Finset V :=
  closedWithin G K.C u ∪ (closedWithin G K.C u).biUnion K.part

theorem fullBlock_no_escape {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hΔ : MaxDegreeLE G Δ) (hcore : OptimalCoronaCore K Δ k) {u : V} (hu : u ∈ K.C) :
    ∀ x ∈ fullBlock K u, ∀ y, G.Adj x y → y ∈ fullBlock K u := by
  classical
  intro x hx y hxy
  have hyCQ : y ∈ K.C ∪ K.Q := by rw [K.union_eq]; exact mem_univ _
  rcases mem_union.mp hx with hxC | hxQ
  · have hxcore := closedWithin_subset hu hxC
    rcases mem_union.mp hyCQ with hyC | hyQ
    · have hyblock : y ∈ closedWithin G K.C x := mem_insert_of_mem (mem_filter.mpr ⟨hyC, hxy⟩)
      rw [(block_member_same hcore.1 hu hxC).2] at hyblock
      exact mem_union_left _ hyblock
    · have hyN : y ∈ neighbors G univ x := mem_filter.mpr ⟨mem_univ _, hxy⟩
      rw [saturated_neighbors K Δ hΔ hxcore (hcore.2.1 x hxcore).2] at hyN
      rcases mem_union.mp hyN with hyN | hyP
      · exact (disjoint_left.mp K.disjoint (mem_filter.mp hyN).1 hyQ).elim
      · exact mem_union_right _ (mem_biUnion.mpr ⟨x, hxC, hyP⟩)
  · obtain ⟨c, hc, hxc⟩ := mem_biUnion.mp hxQ
    have hcC := closedWithin_subset hu hc
    have hxQ' := K.part_subset c hcC hxc
    rcases mem_union.mp hyCQ with hyC | hyQ
    · have he := saturated_unique_neighbor K Δ hΔ (fun v hv => (hcore.2.1 v hv).2) hcC hxc hyC hxy.symm
      exact mem_union_left _ (he.symm ▸ hc)
    · exact (hcore.2.2 x hxQ' y hyQ hxy).elim

theorem fullBlock_reachable_iff {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hΔ : MaxDegreeLE G Δ) (hcore : OptimalCoronaCore K Δ k) {u : V} (hu : u ∈ K.C) (x : V) :
    G.Reachable u x ↔ x ∈ fullBlock K u := by
  classical
  constructor
  · rintro ⟨p⟩
    have hwalk : ∀ {a b : V}, G.Walk a b → a ∈ fullBlock K u → b ∈ fullBlock K u := by
      intro a b p
      induction p with
      | nil => exact id
      | cons h p ih =>
        intro ha
        exact ih (fullBlock_no_escape K Δ k hΔ hcore hu _ ha _ h)
    exact hwalk p (mem_union_left _ (mem_insert_self _ _))
  · intro hx
    have hcoreReach : ∀ c ∈ closedWithin G K.C u, G.Reachable u c := by
      intro c hc
      rcases mem_insert.mp hc with rfl | hc
      · exact SimpleGraph.Reachable.refl _
      · exact (mem_filter.mp hc).2.reachable
    rcases mem_union.mp hx with hx | hx
    · exact hcoreReach x hx
    · obtain ⟨c, hc, hxc⟩ := mem_biUnion.mp hx
      exact (hcoreReach c hc).trans ((K.part_adj c (closedWithin_subset hu hc) x hxc).reachable)

/-- Explicit graph isomorphism from the standard complete-core corona to
one original connected component, including every private leaf. -/
theorem corona_component_iso {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hΔ : MaxDegreeLE G Δ) (hcore : OptimalCoronaCore K Δ k) {u : V} (hu : u ∈ K.C) :
    Nonempty (corona (closedWithin G K.C u).card (K.part u).card ≃g
      G.induce (fullBlock K u : Set V)) := by
  classical
  let S := closedWithin G K.C u
  let a := (K.part u).card
  let ec : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp : Fintype.card S = S.card)).symm
  have hpart : ∀ c : S, (K.part c.val).card = a := by
    intro c
    have hh := block_member_same hcore.1 hu c.property
    have he := congrArg Finset.card hh.2
    rw [card_closedWithin, card_closedWithin] at he
    have hs := (hcore.2.1 c.val hh.1).2
    have hu' := (hcore.2.1 u hu).2
    dsimp [a]
    omega
  let ep : (c : S) → Fin a ≃ K.part c.val := fun c =>
    (Fintype.equivFinOfCardEq (by simpa using hpart c : Fintype.card (K.part c.val) = a)).symm
  let W := {z // z ∈ (fullBlock K u : Set V)}
  let f : CoronaVertex S.card a → W := fun z =>
    match z.2 with
    | none => ⟨(ec z.1).val, mem_union_left _ (ec z.1).property⟩
    | some j => ⟨(ep (ec z.1) j).val,
        mem_union_right _ (mem_biUnion.mpr ⟨(ec z.1).val, (ec z.1).property, (ep (ec z.1) j).property⟩)⟩
  have hcoreC (i : Fin S.card) : (ec i).val ∈ K.C := closedWithin_subset hu (ec i).property
  have hleafQ (i : Fin S.card) (j : Fin a) : (ep (ec i) j).val ∈ K.Q :=
    K.part_subset _ (hcoreC i) (ep (ec i) j).property
  have hinj : Function.Injective f := by
    rintro ⟨i, xi⟩ ⟨j, xj⟩ he
    have hv := congrArg Subtype.val he
    cases xi with
    | none =>
      cases xj with
      | none =>
        change (ec i).val = (ec j).val at hv
        have hij := ec.injective (Subtype.ext hv)
        exact Prod.ext hij rfl
      | some l =>
        change (ec i).val = (ep (ec j) l).val at hv
        exact (disjoint_left.mp K.disjoint (hv ▸ hcoreC i) (hleafQ j l)).elim
    | some l =>
      cases xj with
      | none =>
        change (ep (ec i) l).val = (ec j).val at hv
        exact (disjoint_left.mp K.disjoint (hv.symm ▸ hcoreC j) (hleafQ i l)).elim
      | some t =>
        change (ep (ec i) l).val = (ep (ec j) t).val at hv
        have hc : (ec i).val = (ec j).val := by
          by_contra hn
          exact disjoint_left.mp (K.part_disjoint _ (hcoreC i) _ (hcoreC j) hn)
            (ep (ec i) l).property (hv.symm ▸ (ep (ec j) t).property)
        have hij := ec.injective (Subtype.ext hc)
        subst j
        have hlt := (ep (ec i)).injective (Subtype.ext hv)
        subst t
        rfl
  have hsurj : Function.Surjective f := by
    intro z
    rcases mem_union.mp z.property with hzS | hzP
    · refine ⟨(ec.symm ⟨z.val, hzS⟩, none), ?_⟩
      apply Subtype.ext
      simp [f]
    · obtain ⟨c, hc, hzc⟩ := mem_biUnion.mp hzP
      refine ⟨(ec.symm ⟨c, hc⟩, some ((ep ⟨c, hc⟩).symm ⟨z.val, hzc⟩)), ?_⟩
      apply Subtype.ext
      change ((ep (ec (ec.symm ⟨c, hc⟩))) ((ep ⟨c, hc⟩).symm ⟨z.val, hzc⟩)).val = z.val
      have hec := ec.apply_symm_apply (⟨c, hc⟩ : S)
      erw [hec]
      exact congrArg Subtype.val ((ep ⟨c, hc⟩).apply_symm_apply ⟨z.val, hzc⟩)
  refine ⟨{ toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩, map_rel_iff' := ?_ }⟩
  rintro ⟨i, xi⟩ ⟨j, xj⟩
  cases xi with
  | none =>
    cases xj with
    | none =>
      change G.Adj (ec i).val (ec j).val ↔ i ≠ j
      constructor
      · intro h he
        subst j
        exact h.ne rfl
      · intro h
        apply block_clique hcore.1 hu _ (ec i).property _ (ec j).property
        intro he
        exact h (ec.injective (Subtype.ext he))
    | some l =>
      change G.Adj (ec i).val (ep (ec j) l).val ↔ i = j
      constructor
      · intro h
        have he := saturated_unique_neighbor K Δ hΔ (fun v hv => (hcore.2.1 v hv).2)
          (hcoreC j) (ep (ec j) l).property (hcoreC i) h
        exact ec.injective (Subtype.ext he)
      · intro he
        subst j
        exact K.part_adj _ (hcoreC i) _ (ep (ec i) l).property
  | some l =>
    cases xj with
    | none =>
      change G.Adj (ep (ec i) l).val (ec j).val ↔ i = j
      constructor
      · intro h
        have he := saturated_unique_neighbor K Δ hΔ (fun v hv => (hcore.2.1 v hv).2)
          (hcoreC i) (ep (ec i) l).property (hcoreC j) h.symm
        exact (ec.injective (Subtype.ext he)).symm
      · intro he
        subst j
        exact (K.part_adj _ (hcoreC i) _ (ep (ec i) l).property).symm
    | some t =>
      change G.Adj (ep (ec i) l).val (ep (ec j) t).val ↔ False
      exact iff_false_intro (hcore.2.2 _ (hleafQ i l) _ (hleafQ j t))

/-- Every actual component in the equality case is an optimal corona;
the component vertex set is characterized by original-graph reachability. -/
theorem equality_actual_components {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ) (heq : deficit G Δ k = 0) :
    ∀ u ∈ K.C,
      (K.part u).card ∈ optimalParameters Δ k ∧
      (closedWithin G K.C u).card + (K.part u).card = Δ + 1 ∧
      (∀ x, G.Reachable u x ↔ x ∈ fullBlock K u) ∧
      Nonempty (corona (closedWithin G K.C u).card (K.part u).card ≃g
        G.induce (fullBlock K u : Set V)) := by
  intro u hu
  have hs := equality_has_optimal_corona_core K Δ k hlarge hΔ heq
  exact ⟨(hs.2.1 u hu).1, (equality_core_blocks K Δ k hlarge hΔ heq u hu).2.2.1,
    fullBlock_reachable_iff K Δ k hΔ hs hu, corona_component_iso K Δ k hΔ hs hu⟩

theorem every_vertex_in_corona_component {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ) (heq : deficit G Δ k = 0) (x : V) :
    ∃ u ∈ K.C, G.Reachable u x ∧ (K.part u).card ∈ optimalParameters Δ k ∧
      (closedWithin G K.C u).card + (K.part u).card = Δ + 1 ∧
      (∀ y, G.Reachable x y ↔ y ∈ fullBlock K u) ∧
      Nonempty (corona (closedWithin G K.C u).card (K.part u).card ≃g
        G.induce (fullBlock K u : Set V)) := by
  classical
  have hx : ∃ u ∈ K.C, G.Reachable u x := by
    by_cases hxC : x ∈ K.C
    · exact ⟨x, hxC, SimpleGraph.Reachable.refl _⟩
    · obtain ⟨u, hu, hux⟩ := K.dominates x hxC
      exact ⟨u, hu, hux.reachable⟩
  obtain ⟨u, hu, hux⟩ := hx
  obtain ⟨ha, hm, hcomponent, hiso⟩ := equality_actual_components K Δ k hlarge hΔ heq u hu
  refine ⟨u, hu, hux, ha, hm, ?_, hiso⟩
  intro y
  constructor
  · intro hxy
    exact (hcomponent y).mp (hux.trans hxy)
  · intro hy
    exact hux.symm.trans ((hcomponent y).mpr hy)

end DirectionA
