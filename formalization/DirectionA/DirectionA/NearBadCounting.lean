import DirectionA.NoncleanDefectCover

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem coreBoundary_subset (G : SimpleGraph V) (C B : Finset V) : coreBoundary G C B ⊆ C := by
  classical
  intro x hx
  obtain ⟨b, hb, hx⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp hx).1

noncomputable def goodBoundary (G : SimpleGraph V) (C S : Finset V) : Finset V :=
  S ∩ coreBoundary G C (C \ S)

theorem goodBoundary_bad_neighbor (G : SimpleGraph V) (C S : Finset V) {x : V}
    (hx : x ∈ goodBoundary G C S) : ∃ b ∈ C \ S, b ∈ neighbors G C x := by
  classical
  obtain ⟨b, hb, hxb⟩ := mem_biUnion.mp (mem_inter.mp hx).2
  exact ⟨b, hb, mem_filter.mpr ⟨(mem_sdiff.mp hb).1, (mem_filter.mp hxb).2.symm⟩⟩

/-- A good vertex at distance at most two from a bad vertex is in the
good closed neighbourhood of a good boundary vertex. Bad intermediate
vertices only contribute to the first boundary layer. -/
theorem nearBadGood_subset_boundary_closed (G : SimpleGraph V) (C S : Finset V) :
    nearBadGood G C S ⊆ (goodBoundary G C S).biUnion (closedWithin G S) := by
  classical
  intro x hx
  have hxS := (mem_inter.mp hx).1
  have hxNear := (mem_coreNearTwo G C (C \ S) x).mp (mem_inter.mp hx).2
  have hself (hxb : x ∈ coreBoundary G C (C \ S)) :
      x ∈ (goodBoundary G C S).biUnion (closedWithin G S) :=
    mem_biUnion.mpr ⟨x, mem_inter.mpr ⟨hxS, hxb⟩, mem_insert_self _ _⟩
  rcases hxNear with hxB | hxB | hxB
  · exact ((mem_sdiff.mp hxB).2 hxS).elim
  · exact hself hxB
  · obtain ⟨y, hy, hxy⟩ := mem_biUnion.mp hxB
    by_cases hyS : y ∈ S
    · exact mem_biUnion.mpr ⟨y, mem_inter.mpr ⟨hyS, hy⟩,
        mem_insert_of_mem (mem_filter.mpr ⟨hxS, (mem_filter.mp hxy).2⟩)⟩
    · have hyB : y ∈ C \ S := mem_sdiff.mpr ⟨coreBoundary_subset G C (C \ S) hy, hyS⟩
      exact hself (mem_biUnion.mpr ⟨y, hyB, hxy⟩)

theorem goodBoundary_closed_card (G : SimpleGraph V) (C S : Finset V) (hS : S ⊆ C) {x : V}
    (hx : x ∈ goodBoundary G C S) : (closedWithin G S x).card ≤ degreeIn G C x := by
  classical
  obtain ⟨b, hb, hbx⟩ := goodBoundary_bad_neighbor G C S hx
  have hsub : neighbors G S x ⊆ (neighbors G C x).erase b := by
    intro z hz
    have hzS := (mem_filter.mp hz).1
    have hzb : z ≠ b := by intro he; exact (mem_sdiff.mp hb).2 (he ▸ hzS)
    exact mem_erase.mpr ⟨hzb, mem_filter.mpr ⟨hS hzS, (mem_filter.mp hz).2⟩⟩
  have hc := card_le_card hsub
  rw [card_erase_of_mem hbx] at hc
  have hn : x ∉ neighbors G S x := by intro hh; exact (mem_filter.mp hh).2.ne rfl
  have hp : 0 < (neighbors G C x).card := card_pos.mpr ⟨b, hbx⟩
  unfold closedWithin
  rw [card_insert_of_notMem hn]
  change _ ≤ (neighbors G C x).card
  omega

theorem goodBoundary_card_bound (G : SimpleGraph V) (C S : Finset V) :
    (goodBoundary G C S).card ≤ ∑ b ∈ C \ S, degreeIn G C b := by
  have hc : (goodBoundary G C S).card ≤ (coreBoundary G C (C \ S)).card := card_le_card inter_subset_right
  exact hc.trans card_biUnion_le

/-- The sharp near-bad count used in O.14: D times the sum of bad core degrees. -/
theorem nearBadGood_card_bound (G : SimpleGraph V) (C S : Finset V) (hS : S ⊆ C) (D : ℕ)
    (hD : ∀ x ∈ S, degreeIn G C x ≤ D) :
    (nearBadGood G C S).card ≤ D * ∑ b ∈ C \ S, degreeIn G C b := by
  classical
  have hc := card_le_card (nearBadGood_subset_boundary_closed G C S)
  have hb := card_biUnion_le (s := goodBoundary G C S) (t := closedWithin G S)
  have hs : (∑ x ∈ goodBoundary G C S, (closedWithin G S x).card) ≤
      ∑ _x ∈ goodBoundary G C S, D := by
    apply sum_le_sum
    intro x hx
    exact (goodBoundary_closed_card G C S hS hx).trans (hD x (mem_inter.mp hx).1)
  have hg := goodBoundary_card_bound G C S
  have hm := Nat.mul_le_mul_left D hg
  simpa only [sum_const, Nat.nsmul_eq_mul, Nat.mul_comm] using (hc.trans hb).trans (hs.trans (by simpa [Nat.mul_comm] using hm))

end DirectionA
