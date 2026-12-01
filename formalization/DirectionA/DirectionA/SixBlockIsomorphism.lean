import DirectionA.LeastCoreBlockReplacement

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem private_two_core_cross_iso {G : SimpleGraph V} (K : Allocation G) (B : Finset V)
    (hB : B.card = 2) (hBC : B ⊆ K.C) (hparts : ∀ c ∈ B, (K.part c).card = 2)
    (hclique : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y)
    (hprivate : ∀ c ∈ B, ∀ x ∈ K.part c, ∀ d ∈ B, G.Adj d x → d = c)
    (hsame : ∀ c ∈ B, ∀ x ∈ K.part c, ∀ y ∈ K.part c, ¬ G.Adj x y) :
    ∃ r : SixMatrix, Nonempty (sixGraph r ≃g G.induce ((B ∪ B.biUnion K.part : Finset V) : Set V)) := by
  classical
  let S := B
  let ec : Bool ≃ S := Fintype.equivOfCardEq (by simpa [S] using hB.symm)
  let ep : (c : S) → Bool ≃ K.part c.val := fun c => Fintype.equivOfCardEq (by simp [hparts c.val c.property])
  let r : SixMatrix := fun i j => decide (G.Adj (ep (ec false) i).val (ep (ec true) j).val)
  let W := {z // z ∈ ((B ∪ B.biUnion K.part : Finset V) : Set V)}
  let f : SixVertex → W := fun z =>
    match z.2 with
    | none => ⟨(ec z.1).val, mem_union_left _ (ec z.1).property⟩
    | some j => ⟨(ep (ec z.1) j).val,
        mem_union_right _ (mem_biUnion.mpr ⟨(ec z.1).val, (ec z.1).property, (ep (ec z.1) j).property⟩)⟩
  have hcoreC (i : Bool) : (ec i).val ∈ K.C := hBC (ec i).property
  have hleafQ (i : Bool) (j : Bool) : (ep (ec i) j).val ∈ K.Q :=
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
  refine ⟨r, ⟨{ toEquiv := Equiv.ofBijective f ⟨hinj, hsurj⟩, map_rel_iff' := ?_ }⟩⟩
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
        apply hclique _ (ec i).property _ (ec j).property
        intro he
        exact h (ec.injective (Subtype.ext he))
    | some l =>
      change G.Adj (ec i).val (ep (ec j) l).val ↔ i = j
      constructor
      · intro h
        have he := hprivate (ec j).val (ec j).property _ (ep (ec j) l).property (ec i).val (ec i).property h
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
        have he := hprivate (ec i).val (ec i).property _ (ep (ec i) l).property (ec j).val (ec j).property h.symm
        exact (ec.injective (Subtype.ext he)).symm
      · intro he
        subst j
        exact (K.part_adj _ (hcoreC i) _ (ep (ec i) l).property).symm
    | some t =>
      change G.Adj (ep (ec i) l).val (ep (ec j) t).val ↔ sixAdj r (i,some l) (j,some t)
      cases i <;> cases j
      · simpa only [sixAdj,ne_self_iff_false,false_and] using
          (iff_false_intro (hsame _ (ec false).property _ (ep (ec false) l).property _ (ep (ec false) t).property))
      · change G.Adj (ep (ec false) l).val (ep (ec true) t).val ↔
          (false ≠ true ∧ decide (G.Adj (ep (ec false) l).val (ep (ec true) t).val) = true)
        constructor
        · intro h
          exact ⟨by decide,decide_eq_true h⟩
        · intro h
          exact of_decide_eq_true h.2
      · change G.Adj (ep (ec true) l).val (ep (ec false) t).val ↔
          (true ≠ false ∧ decide (G.Adj (ep (ec false) t).val (ep (ec true) l).val) = true)
        constructor
        · intro h
          exact ⟨by decide,decide_eq_true h.symm⟩
        · intro h
          exact (of_decide_eq_true h.2).symm
      · simpa only [sixAdj,ne_self_iff_false,false_and] using
          (iff_false_intro (hsame _ (ec true).property _ (ep (ec true) l).property _ (ep (ec true) t).property))

theorem critical_six_cross_iso {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G 3)
    (heq : (gammaK G 0 : ℝ) = (Fintype.card V : ℝ)/2) {u : V}
    (hu : u ∈ criticalPositiveCore K) :
    ∃ r : SixMatrix, Nonempty (sixGraph r ≃g G.induce (fullBlock K u : Set V)) := by
  have hb := critical_positive_block K hK 0 hMax heq hu
  have hBC : closedWithin G K.C u ⊆ K.C := closedWithin_subset (mem_filter.mp hu).1
  exact private_two_core_cross_iso K _ (by simpa using hb.1) hBC
    (fun c hc => (mem_filter.mp (hb.2.1 hc)).2) hb.2.2
    (by
      intro c hc x hx d hd hadj
      have hp : x ∈ externalPrivateNeighbors G K.C c :=
        (critical_positive_private K hK 0 hMax heq (hb.2.1 hc)).symm ▸ hx
      exact ((mem_externalPrivateNeighbors G K.C c x).mp hp).2.2 d (hBC hd) hadj)
    (fun c hc => critical_positive_part_independent K hK 0 hMax heq (hb.2.1 hc))

end DirectionA
