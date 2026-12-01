import DirectionA.MinimumDominatingCore
import Mathlib.Combinatorics.Hall.Finite

namespace DirectionA
open Finset ForestBipartite DominationTransfer
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def externalNeighborhood (G : SimpleGraph V) (C S : Finset V) : Finset V :=
  S.biUnion fun v => neighbors G (univ \ C) v

theorem minimum_core_hall (G : SimpleGraph V) (hno : NoIsolates G)
    {C : Finset V} (hC : IsMinimumDominatingCore G C) (S : Finset V) (hSC : S ⊆ C) :
    S.card ≤ (externalNeighborhood G C S).card := by
  classical
  let Y := externalNeighborhood G C S
  have hY : ∀ q ∈ Y, q ∉ C := by
    intro q hq
    obtain ⟨v, hv, hvq⟩ := mem_biUnion.mp hq
    exact (mem_sdiff.mp (mem_filter.mp hvq).1).2
  have hmem : ∀ v ∈ S, ∀ q ∉ C, G.Adj v q → q ∈ Y := by
    intro v hv q hq hvq
    exact mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hq⟩, hvq⟩⟩
  have hdom : Dominates G ((C \ S) ∪ Y) := by
    intro q hq
    by_cases hqS : q ∈ S
    · obtain ⟨x, hx, hqx⟩ := minimum_core_external_neighbor G hno hC (hSC hqS)
      exact ⟨x, mem_union_right _ (hmem q hqS x hx hqx), hqx.symm⟩
    · have hqC : q ∉ C := fun h => hq (mem_union_left _ (mem_sdiff.mpr ⟨h, hqS⟩))
      obtain ⟨v, hv, hvq⟩ := hC.1 q hqC
      have hvS : v ∉ S := fun h => hq (mem_union_right _ (hmem v h q hqC hvq))
      exact ⟨v, mem_union_left _ (mem_sdiff.mpr ⟨hv, hvS⟩), hvq⟩
  have hm := hC.2 ((C \ S) ∪ Y) hdom
  have hu := card_union_le (C \ S) Y
  have hs := card_le_card hSC
  rw [card_sdiff_of_subset hSC] at hu
  change S.card ≤ Y.card
  omega

/-- A4.2.1: an injective neighbor map is an actual matching from every
ordinary minimum dominating core into its complement. -/
theorem minimum_core_external_matching (G : SimpleGraph V) (hno : NoIsolates G)
    {C : Finset V} (hC : IsMinimumDominatingCore G C) :
    ∃ f : C → V, Function.Injective f ∧ ∀ c : C, f c ∉ C ∧ G.Adj c.val (f c) := by
  classical
  have hHall : ∀ s : Finset C, s.card ≤ (s.biUnion fun c => neighbors G (univ \ C) c.val).card := by
    intro s
    have hs : s.image Subtype.val ⊆ C := by
      intro v hv
      obtain ⟨c, _, rfl⟩ := mem_image.mp hv
      exact c.property
    have hh := minimum_core_hall G hno hC (s.image Subtype.val) hs
    have he : externalNeighborhood G C (s.image Subtype.val) = s.biUnion (fun c => neighbors G (univ \ C) c.val) := by
      ext q
      constructor
      · intro h
        obtain ⟨v, hv, hvq⟩ := mem_biUnion.mp h
        obtain ⟨c, hc, rfl⟩ := mem_image.mp hv
        exact mem_biUnion.mpr ⟨c, hc, hvq⟩
      · intro h
        obtain ⟨c, hc, hcq⟩ := mem_biUnion.mp h
        exact mem_biUnion.mpr ⟨c.val, mem_image_of_mem Subtype.val hc, hcq⟩
    rw [he, card_image_of_injective s Subtype.val_injective] at hh
    exact hh
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective'
    (fun c : C => neighbors G (univ \ C) c.val)).mp hHall
  refine ⟨f, hf, ?_⟩
  intro c
  obtain ⟨hq, ha⟩ := mem_filter.mp (hmem c)
  exact ⟨(mem_sdiff.mp hq).2, ha⟩

end DirectionA
