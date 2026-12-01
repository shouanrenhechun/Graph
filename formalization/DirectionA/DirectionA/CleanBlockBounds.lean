import DirectionA.OwnershipSlack
import DirectionA.CoronaComponents

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem clean_reachable_iff_closed (G : SimpleGraph V) (C S : Finset V) {u : C}
    (hc : CleanCoreAt G C S u) (x : C) :
    (G.induce (C : Set V)).Reachable u x ↔ x.val ∈ closedWithin G C u.val := by
  classical
  constructor
  · intro hx
    by_cases he : x.val = u.val
    · exact mem_insert.mpr (Or.inl he)
    · have ha := hc.2 u x (SimpleGraph.Reachable.refl u) hx (fun hh => he (congrArg Subtype.val hh).symm)
      exact mem_insert_of_mem (mem_filter.mpr ⟨x.property, ha⟩)
  · intro hx
    rcases mem_insert.mp hx with he | hx
    · have hux : u = x := Subtype.ext he.symm
      rw [← hux]
    · exact SimpleGraph.Adj.reachable (G := G.induce (C : Set V)) (mem_filter.mp hx).2

theorem clean_closed_good (G : SimpleGraph V) (C S : Finset V) {u : C} (hc : CleanCoreAt G C S u) :
    closedWithin G C u.val ⊆ S := by
  intro x hx
  let y : C := ⟨x, closedWithin_subset u.property hx⟩
  exact hc.1 y ((clean_reachable_iff_closed G C S hc y).mpr hx)

theorem clean_closed_member_same (G : SimpleGraph V) (C S : Finset V) {u : C}
    (hc : CleanCoreAt G C S u) {x : V} (hx : x ∈ closedWithin G C u.val) :
    closedWithin G C x = closedWithin G C u.val := by
  classical
  let y : C := ⟨x, closedWithin_subset u.property hx⟩
  have hy := (clean_reachable_iff_closed G C S hc y).mpr hx
  have hyc := cleanCoreAt_reachable G C S hc hy
  ext z
  constructor
  · intro hz
    let t : C := ⟨z, closedWithin_subset y.property hz⟩
    have hyt := (clean_reachable_iff_closed G C S hyc t).mpr hz
    exact (clean_reachable_iff_closed G C S hc t).mp (hy.trans hyt)
  · intro hz
    let t : C := ⟨z, closedWithin_subset u.property hz⟩
    have hut := (clean_reachable_iff_closed G C S hc t).mpr hz
    exact (clean_reachable_iff_closed G C S hyc t).mp (hy.symm.trans hut)

theorem clean_part_card_same {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) {u : K.C}
    (hc : CleanCoreAt G K.C (goodCores K Δ k) u) {x : V} (hx : x ∈ closedWithin G K.C u.val) :
    (K.part x).card = (K.part u.val).card := by
  have hxGood := clean_closed_good G K.C (goodCores K Δ k) hc hx
  have huGood := hc.1 u (SimpleGraph.Reachable.refl u)
  have hsatx := ((mem_goodCores K Δ k x).mp hxGood).2.2
  have hsatu := ((mem_goodCores K Δ k u.val).mp huGood).2.2
  have he := congrArg Finset.card (clean_closed_member_same G K.C (goodCores K Δ k) hc hx)
  rw [card_closedWithin, card_closedWithin] at he
  omega

noncomputable def maximumGoodBlockSize (Δ k : ℕ) : ℕ :=
  (optimalParameters Δ k).sup fun a => (Δ - a + 1) * (a + 1)

theorem maximumGoodBlockSize_le_square (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) :
    maximumGoodBlockSize Δ k ≤ Δ^2 := by
  apply Finset.sup_le_iff.mpr
  intro a ha
  have hb := (mem_Icc.mp ((mem_optimalParameters Δ k a).mp ha).1)
  have h₁ : Δ - a + 1 ≤ Δ := by omega
  have h₂ : a + 1 ≤ Δ := by omega
  simpa only [pow_two] using Nat.mul_le_mul h₁ h₂

theorem clean_fullBlock_card_bound {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) {u : K.C}
    (hc : CleanCoreAt G K.C (goodCores K Δ k) u) : (fullBlock K u.val).card ≤ maximumGoodBlockSize Δ k := by
  classical
  have hcard := ownedCoreDeletion_card_sum K (closedWithin G K.C u.val)
  have hs : (∑ x ∈ closedWithin G K.C u.val, ((K.part x).card + 1)) =
      (closedWithin G K.C u.val).card * ((K.part u.val).card + 1) := by
    rw [sum_congr rfl (fun x hx => congrArg (fun n => n + 1) (clean_part_card_same K Δ k hc hx))]
    simp
  rw [hs] at hcard
  have huGood := hc.1 u (SimpleGraph.Reachable.refl u)
  have hg := (mem_goodCores K Δ k u.val).mp huGood
  have hm : (closedWithin G K.C u.val).card = Δ - (K.part u.val).card + 1 := by
    rw [card_closedWithin]
    omega
  rw [hm] at hcard
  have hsup : (Δ - (K.part u.val).card + 1) * ((K.part u.val).card + 1) ≤ maximumGoodBlockSize Δ k :=
    Finset.le_sup (f := fun a => (Δ - a + 1) * (a + 1)) hg.2.1
  exact hcard.trans hsup

theorem fullBlock_part_iff {G : SimpleGraph V} (K : Allocation G) {u c q : V}
    (hu : u ∈ K.C) (hc : c ∈ K.C) (hq : q ∈ K.part c) :
    q ∈ fullBlock K u ↔ c ∈ closedWithin G K.C u := by
  classical
  constructor
  · intro hh
    rcases mem_union.mp hh with hqc | hqp
    · exact (disjoint_left.mp K.disjoint (closedWithin_subset hu hqc) (K.part_subset c hc hq)).elim
    · obtain ⟨d, hd, hqd⟩ := mem_biUnion.mp hqp
      have he : c = d := by
        by_contra hn
        exact disjoint_left.mp (K.part_disjoint c hc d (closedWithin_subset hu hd) hn) hq hqd
      exact he.symm ▸ hd
  · intro hh
    exact mem_union_right _ (mem_biUnion.mpr ⟨c, hh, hq⟩)

theorem part_subset_fullBlock {G : SimpleGraph V} (K : Allocation G) (c : V) : K.part c ⊆ fullBlock K c := by
  intro q hq
  exact mem_union_right _ (mem_biUnion.mpr ⟨c, mem_insert_self _ _, hq⟩)

theorem fullBlock_core_iff {G : SimpleGraph V} (K : Allocation G) {u x : V}
    (hu : u ∈ K.C) (hx : x ∈ K.C) : x ∈ fullBlock K u ↔ x ∈ closedWithin G K.C u :=
  ownedCoreDeletion_core_iff K (closedWithin G K.C u) (closedWithin_subset hu) hx

theorem clean_fullBlocks_meet_eq {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) {u v : K.C}
    (hu : CleanCoreAt G K.C (goodCores K Δ k) u) (hv : CleanCoreAt G K.C (goodCores K Δ k) v)
    (hmeet : (fullBlock K u.val ∩ fullBlock K v.val).Nonempty) : fullBlock K u.val = fullBlock K v.val := by
  classical
  obtain ⟨x, hx⟩ := hmeet
  have hxCQ : x ∈ K.C ∪ K.Q := by rw [K.union_eq]; exact mem_univ _
  have hshared : ∃ c ∈ closedWithin G K.C u.val, c ∈ closedWithin G K.C v.val := by
    rcases mem_union.mp hxCQ with hxC | hxQ
    · exact ⟨x, (fullBlock_core_iff K u.property hxC).mp (mem_inter.mp hx).1,
        (fullBlock_core_iff K v.property hxC).mp (mem_inter.mp hx).2⟩
    · obtain ⟨c, hc, hxc⟩ := exists_part_owner K hxQ
      exact ⟨c, (fullBlock_part_iff K u.property hc hxc).mp (mem_inter.mp hx).1,
        (fullBlock_part_iff K v.property hc hxc).mp (mem_inter.mp hx).2⟩
  obtain ⟨c, hcu, hcv⟩ := hshared
  have he : closedWithin G K.C u.val = closedWithin G K.C v.val :=
    (clean_closed_member_same G K.C _ hu hcu).symm.trans (clean_closed_member_same G K.C _ hv hcv)
  simp only [fullBlock, he]

end DirectionA
