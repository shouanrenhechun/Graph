import DirectionA.ClosedInducedComponents

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Explicit corona isomorphism from structural block hypotheses only. -/
theorem private_block_corona_iso {G : SimpleGraph V} (K : Allocation G) (B : Finset V)
    (a : ℕ) (hBC : B ⊆ K.C) (hparts : ∀ c ∈ B, (K.part c).card = a)
    (hclique : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y)
    (hprivate : ∀ c ∈ B, ∀ x ∈ K.part c, ∀ d ∈ B, G.Adj d x → d = c)
    (hind : ∀ c ∈ B, ∀ d ∈ B, ∀ x ∈ K.part c, ∀ y ∈ K.part d, ¬ G.Adj x y) :
    Nonempty (corona B.card a ≃g G.induce ((B ∪ B.biUnion K.part : Finset V) : Set V)) := by
  classical
  let S := B
  let ec : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp : Fintype.card S = S.card)).symm
  have hpart : ∀ c : S, (K.part c.val).card = a := fun c => hparts c.val c.property
  let ep : (c : S) → Fin a ≃ K.part c.val := fun c =>
    (Fintype.equivFinOfCardEq (by simpa using hpart c : Fintype.card (K.part c.val) = a)).symm
  let W := {z // z ∈ ((B ∪ B.biUnion K.part : Finset V) : Set V)}
  let f : CoronaVertex S.card a → W := fun z =>
    match z.2 with
    | none => ⟨(ec z.1).val, mem_union_left _ (ec z.1).property⟩
    | some j => ⟨(ep (ec z.1) j).val,
        mem_union_right _ (mem_biUnion.mpr ⟨(ec z.1).val, (ec z.1).property, (ep (ec z.1) j).property⟩)⟩
  have hcoreC (i : Fin S.card) : (ec i).val ∈ K.C := hBC (ec i).property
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
      change G.Adj (ep (ec i) l).val (ep (ec j) t).val ↔ False
      exact iff_false_intro (hind _ (ec i).property _ (ec j).property _ (ep (ec i) l).property _ (ep (ec j) t).property)

theorem critical_positive_corona_iso {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hk : 1 ≤ k) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) {u : V}
    (hu : u ∈ criticalPositiveCore K) :
    Nonempty (corona (2*k+2) 2 ≃g G.induce (fullBlock K u : Set V)) := by
  have hb := critical_positive_block K hK k hMax heq hu
  have hBC : closedWithin G K.C u ⊆ K.C := closedWithin_subset (mem_filter.mp hu).1
  have hi := private_block_corona_iso K (closedWithin G K.C u) 2 hBC
    (fun c hc => (mem_filter.mp (hb.2.1 hc)).2) hb.2.2
    (by
      intro c hc x hx d hd hadj
      have hp : x ∈ externalPrivateNeighbors G K.C c :=
        (critical_positive_private K hK k hMax heq (hb.2.1 hc)).symm ▸ hx
      exact ((mem_externalPrivateNeighbors G K.C c x).mp hp).2.2 d (hBC hd) hadj)
    (fun c hc d hd x hx y hy => critical_positive_external_independent K hK k hk hMax heq
      c (hb.2.1 hc) d (hb.2.1 hd) x hx y hy)
  rw [hb.1] at hi
  exact hi

theorem critical_positive_corona_reachable {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hk : 1 ≤ k) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) {u : V}
    (hu : u ∈ criticalPositiveCore K) :
    Nonempty (corona (2*k+2) 2 ≃g G.induce {z | G.Reachable u z}) := by
  obtain ⟨f⟩ := critical_positive_corona_iso K hK k hk hMax heq hu
  let e : G.induce (fullBlock K u : Set V) ≃g G.induce {z | G.Reachable u z} := {
    toFun := fun z => ⟨z.val,(critical_fullBlock_reachable_iff K hK k hMax heq hu z.val).mpr z.property⟩
    invFun := fun z => ⟨z.val,(critical_fullBlock_reachable_iff K hK k hMax heq hu z.val).mp z.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := Iff.rfl }
  exact ⟨f.trans e⟩

end DirectionA
