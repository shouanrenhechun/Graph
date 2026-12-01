import DirectionA.ExactCoronaStability

namespace DirectionA
open Finset ForestBipartite DominationTransfer
variable {V : Type*} [Fintype V] [DecidableEq V]

def IsMinimumDominatingCore (G : SimpleGraph V) (C : Finset V) : Prop :=
  Dominates G C ∧ ∀ D : Finset V, Dominates G D → C.card ≤ D.card

/-- Ordinary minimum domination, then minimum actual internal edge count.
The second minimization has the opposite direction to the older private-core
construction and is needed specifically for the half-range argument. -/
def IsLeastEdgeMinimumCore (G : SimpleGraph V) (C : Finset V) : Prop :=
  IsMinimumDominatingCore G C ∧ ∀ D : Finset V, Dominates G D → D.card = C.card →
    (edgePairs G C).card ≤ (edgePairs G D).card

theorem exists_minimum_dominating_core (G : SimpleGraph V) : ∃ C, IsMinimumDominatingCore G C := by
  classical
  let doms := (univ : Finset V).powerset.filter (Dominates G)
  have hu : (univ : Finset V) ∈ doms := by simp [doms, Dominates]
  obtain ⟨C, hC, hmin⟩ := doms.exists_min_image Finset.card ⟨univ, hu⟩
  refine ⟨C, (mem_filter.mp hC).2, ?_⟩
  intro D hD
  exact hmin D (by simp [doms, hD])

theorem exists_least_edge_minimum_core (G : SimpleGraph V) : ∃ C, IsLeastEdgeMinimumCore G C := by
  classical
  obtain ⟨C₀, hC₀⟩ := exists_minimum_dominating_core G
  let opts := (univ : Finset V).powerset.filter fun D => Dominates G D ∧ D.card = C₀.card
  have h₀ : C₀ ∈ opts := by simp [opts, hC₀.1]
  obtain ⟨C, hC, he⟩ := opts.exists_min_image (fun D => (edgePairs G D).card) ⟨C₀, h₀⟩
  obtain ⟨hdom, hcard⟩ := (mem_filter.mp hC).2
  refine ⟨C, ⟨hdom, ?_⟩, ?_⟩
  · intro D hD
    rw [hcard]
    exact hC₀.2 D hD
  · intro D hD hDC
    exact he D (by simp [opts, hD, hDC, hcard])

noncomputable def externalPrivateNeighbors (G : SimpleGraph V) (C : Finset V) (v : V) : Finset V := by
  classical exact (univ \ C).filter fun q => G.Adj v q ∧ ∀ d ∈ C, G.Adj d q → d = v

theorem mem_externalPrivateNeighbors (G : SimpleGraph V) (C : Finset V) (v q : V) :
    q ∈ externalPrivateNeighbors G C v ↔ q ∉ C ∧ G.Adj v q ∧ ∀ d ∈ C, G.Adj d q → d = v := by
  classical simp [externalPrivateNeighbors]

theorem minimum_core_external_neighbor (G : SimpleGraph V) (hno : NoIsolates G)
    {C : Finset V} (hC : IsMinimumDominatingCore G C) {v : V} (hv : v ∈ C) :
    ∃ q ∉ C, G.Adj v q := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨w, hw⟩ := hno v
  have hwC : w ∈ C := by by_contra h; exact hn w h hw
  have hdom : Dominates G (C.erase v) := by
    intro q hq
    by_cases hqv : q = v
    · subst q
      exact ⟨w, mem_erase.mpr ⟨hw.ne.symm, hwC⟩, hw.symm⟩
    · have hqC : q ∉ C := fun h => hq (mem_erase.mpr ⟨hqv, h⟩)
      obtain ⟨d, hd, hdq⟩ := hC.1 q hqC
      have hdv : d ≠ v := by intro h; subst d; exact hn q hqC hdq
      exact ⟨d, mem_erase.mpr ⟨hdv, hd⟩, hdq⟩
  have hm := hC.2 (C.erase v) hdom
  rw [card_erase_of_mem hv] at hm
  have hp := card_pos.mpr ⟨v, hv⟩
  omega

theorem minimum_core_nonisolated_private (G : SimpleGraph V) {C : Finset V}
    (hC : IsMinimumDominatingCore G C) {v w : V} (hv : v ∈ C) (hw : w ∈ C) (hvw : G.Adj v w) :
    (externalPrivateNeighbors G C v).Nonempty := by
  classical
  by_contra hn
  have halt : ∀ q ∉ C, G.Adj v q → ∃ d ∈ C, d ≠ v ∧ G.Adj d q := by
    intro q hq hvq
    by_contra h
    push Not at h
    apply hn
    refine ⟨q, (mem_externalPrivateNeighbors G C v q).mpr ⟨hq, hvq, ?_⟩⟩
    intro d hd hdq
    by_contra hdv
    exact h d hd hdv hdq
  have hdom : Dominates G (C.erase v) := by
    intro q hq
    by_cases hqv : q = v
    · subst q
      exact ⟨w, mem_erase.mpr ⟨hvw.ne.symm, hw⟩, hvw.symm⟩
    · have hqC : q ∉ C := fun h => hq (mem_erase.mpr ⟨hqv, h⟩)
      obtain ⟨d, hd, hdq⟩ := hC.1 q hqC
      by_cases hdv : d = v
      · subst d
        obtain ⟨e, he, hev, heq⟩ := halt q hqC hdq
        exact ⟨e, mem_erase.mpr ⟨hev, he⟩, heq⟩
      · exact ⟨d, mem_erase.mpr ⟨hdv, hd⟩, hdq⟩
  have hm := hC.2 (C.erase v) hdom
  rw [card_erase_of_mem hv] at hm
  have hp := card_pos.mpr ⟨v, hv⟩
  omega

theorem edgePairs_mono (G : SimpleGraph V) {A B : Finset V} (hAB : A ⊆ B) :
    edgePairs G A ⊆ edgePairs G B := by
  classical
  intro e he
  obtain ⟨hp, ha⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hAB (mem_product.mp hp).1, hAB (mem_product.mp hp).2⟩, ha⟩

theorem edgePairs_erase_strict (G : SimpleGraph V) {C : Finset V} {v w : V}
    (hv : v ∈ C) (hw : w ∈ C) (hAdj : G.Adj v w) : edgePairs G (C.erase v) ⊂ edgePairs G C := by
  classical
  apply ssubset_iff_subset_ne.mpr
  refine ⟨edgePairs_mono G (erase_subset _ _), ?_⟩
  intro he
  have hmem : (v, w) ∈ edgePairs G C := mem_filter.mpr ⟨mem_product.mpr ⟨hv, hw⟩, hAdj⟩
  rw [← he] at hmem
  exact (notMem_erase v C) (mem_product.mp (mem_filter.mp hmem).1).1

theorem edgePairs_insert_isolated (G : SimpleGraph V) (C : Finset V) (x : V)
    (hx : ∀ v ∈ C, ¬ G.Adj x v) : edgePairs G (insert x C) = edgePairs G C := by
  classical
  apply le_antisymm
  · intro e he
    obtain ⟨hp, ha⟩ := mem_filter.mp he
    obtain ⟨hu, hv⟩ := mem_product.mp hp
    have huC : e.1 ∈ C := by
      rcases mem_insert.mp hu with hu | hu
      · rw [hu] at ha
        rcases mem_insert.mp hv with hv | hv
        · exact (ha.ne hv.symm).elim
        · exact (hx e.2 hv ha).elim
      · exact hu
    have hvC : e.2 ∈ C := by
      rcases mem_insert.mp hv with hv | hv
      · rw [hv] at ha
        exact (hx e.1 huC ha.symm).elim
      · exact hv
    exact mem_filter.mpr ⟨mem_product.mpr ⟨huC, hvC⟩, ha⟩
  · exact edgePairs_mono G (subset_insert _ _)

/-- A4.2.2: minimum internal edges forces at least two external private
neighbors at every nonisolated ordinary minimum core vertex. -/
theorem least_edge_core_two_private (G : SimpleGraph V) {C : Finset V}
    (hC : IsLeastEdgeMinimumCore G C) {v w : V} (hv : v ∈ C) (hw : w ∈ C) (hAdj : G.Adj v w) :
    2 ≤ (externalPrivateNeighbors G C v).card := by
  classical
  by_contra hn
  have hne := minimum_core_nonisolated_private G hC.1 hv hw hAdj
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hxC, hvx, hpriv⟩ := (mem_externalPrivateNeighbors G C v x).mp hx
  have hsingle : externalPrivateNeighbors G C v = {x} := by
    have hc : (externalPrivateNeighbors G C v).card = 1 := by have hp := card_pos.mpr ⟨x, hx⟩; omega
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hx) (by simp [hc])).symm
  have halt : ∀ q ∉ C, G.Adj v q → q ≠ x → ∃ d ∈ C, d ≠ v ∧ G.Adj d q := by
    intro q hq hvq hqx
    by_contra hd
    push Not at hd
    have hqp : q ∈ externalPrivateNeighbors G C v := (mem_externalPrivateNeighbors G C v q).mpr
      ⟨hq, hvq, fun d hdC hdq => by by_contra hdv; exact hd d hdC hdv hdq⟩
    rw [hsingle] at hqp
    exact hqx (mem_singleton.mp hqp)
  let D := insert x (C.erase v)
  have hdom : Dominates G D := by
    intro q hq
    have hqx : q ≠ x := fun he => hq (mem_insert.mpr (Or.inl he))
    by_cases hqv : q = v
    · subst q
      exact ⟨x, mem_insert_self _ _, hvx.symm⟩
    · have hqC : q ∉ C := fun h => hq (mem_insert_of_mem (mem_erase.mpr ⟨hqv, h⟩))
      obtain ⟨d, hd, hdq⟩ := hC.1.1 q hqC
      by_cases hdv : d = v
      · subst d
        obtain ⟨e, he, hev, heq⟩ := halt q hqC hdq hqx
        exact ⟨e, mem_insert_of_mem (mem_erase.mpr ⟨hev, he⟩), heq⟩
      · exact ⟨d, mem_insert_of_mem (mem_erase.mpr ⟨hdv, hd⟩), hdq⟩
  have hcard : D.card = C.card := by
    dsimp [D]
    rw [card_insert_of_notMem (fun h => hxC (mem_of_mem_erase h)), card_erase_of_mem hv]
    have hp := card_pos.mpr ⟨v, hv⟩
    omega
  have he : edgePairs G D = edgePairs G (C.erase v) := by
    apply edgePairs_insert_isolated
    intro d hd ha
    exact (mem_erase.mp hd).1 (hpriv d (mem_of_mem_erase hd) ha.symm)
  have hmin := hC.2 D hdom hcard
  rw [he] at hmin
  have hstrict := card_lt_card (edgePairs_erase_strict G hv hw hAdj)
  omega

end DirectionA
