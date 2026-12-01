import DirectionA.MatchingBlockDeletion

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem clean_closed_clique {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) {u : V} {hu : u ∈ K.C}
    (hc : CleanCoreAt G K.C (goodCores K Δ k) ⟨u, hu⟩) :
    ∀ x ∈ closedWithin G K.C u, ∀ y ∈ closedWithin G K.C u, x ≠ y → G.Adj x y := by
  intro x hx y hy hxy
  let xc : K.C := ⟨x, closedWithin_subset hu hx⟩
  let yc : K.C := ⟨y, closedWithin_subset hu hy⟩
  exact hc.2 xc yc ((clean_reachable_iff_closed G K.C _ hc xc).mpr hx)
    ((clean_reachable_iff_closed G K.C _ hc yc).mpr hy) (fun he => hxy (congrArg Subtype.val he))

/-- An explicit corona isomorphism from local original-block properties,
without requiring a global zero-deficit or global equality hypothesis. -/
theorem clean_private_corona_iso {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    {u : V} (hu : u ∈ K.C) (hclean : CleanCoreAt G K.C (goodCores K Δ k) ⟨u, hu⟩)
    (hprivate : ∀ c ∈ closedWithin G K.C u, ∀ q ∈ K.part c, ∀ b ∈ K.C, G.Adj b q → b = c)
    (houtside : ∀ x ∈ K.Q, x ∈ fullBlock K u → ∀ y ∈ K.Q, y ∈ fullBlock K u → ¬ G.Adj x y) :
    Nonempty (corona (closedWithin G K.C u).card (K.part u).card ≃g
      G.induce (fullBlock K u : Set V)) := by
  classical
  let S := closedWithin G K.C u
  let a := (K.part u).card
  let ec : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp : Fintype.card S = S.card)).symm
  have hpart : ∀ c : S, (K.part c.val).card = a := by
    intro c
    exact clean_part_card_same K Δ k hclean c.property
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
  have hleafBlock (i : Fin S.card) (j : Fin a) : (ep (ec i) j).val ∈ fullBlock K u :=
    mem_union_right _ (mem_biUnion.mpr ⟨(ec i).val, (ec i).property, (ep (ec i) j).property⟩)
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
        apply clean_closed_clique K Δ k hclean _ (ec i).property _ (ec j).property
        intro he
        exact h (ec.injective (Subtype.ext he))
    | some l =>
      change G.Adj (ec i).val (ep (ec j) l).val ↔ i = j
      constructor
      · intro h
        have he := hprivate (ec j).val (ec j).property _ (ep (ec j) l).property _ (hcoreC i) h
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
        have he := hprivate (ec i).val (ec i).property _ (ep (ec i) l).property _ (hcoreC j) h.symm
        exact (ec.injective (Subtype.ext he)).symm
      · intro he
        subst j
        exact (K.part_adj _ (hcoreC i) _ (ep (ec i) l).property).symm
    | some t =>
      change G.Adj (ep (ec i) l).val (ep (ec j) t).val ↔ False
      exact iff_false_intro (houtside _ (hleafQ i l) (hleafBlock i l) _ (hleafQ j t) (hleafBlock j t))


end DirectionA
