import DirectionA.CriticalCore

namespace DirectionA
open Finset ForestBipartite DominationTransfer
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Each external private neighbor must miss another private neighbor:
otherwise swapping it into the core preserves domination and reduces edges. -/
theorem least_edge_private_nonneighbor (G : SimpleGraph V) {C : Finset V}
    (hC : IsLeastEdgeMinimumCore G C) {v w p : V} (hv : v ∈ C) (hw : w ∈ C)
    (hvw : G.Adj v w) (hp : p ∈ externalPrivateNeighbors G C v) :
    ∃ q ∈ externalPrivateNeighbors G C v, q ≠ p ∧ ¬ G.Adj p q := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨hpC,hvp,hpriv⟩ := (mem_externalPrivateNeighbors G C v p).mp hp
  let D := insert p (C.erase v)
  have hdom : Dominates G D := by
    intro q hq
    have hqp : q ≠ p := fun he => hq (mem_insert.mpr (Or.inl he))
    by_cases hqv : q = v
    · subst q
      exact ⟨p,mem_insert_self _ _,hvp.symm⟩
    · have hqC : q ∉ C := fun hm => hq (mem_insert_of_mem (mem_erase.mpr ⟨hqv,hm⟩))
      obtain ⟨d,hd,hdq⟩ := hC.1.1 q hqC
      by_cases hdv : d = v
      · subst d
        by_cases halt : ∃ e ∈ C, e ≠ v ∧ G.Adj e q
        · obtain ⟨e,he,hev,heq⟩ := halt
          exact ⟨e,mem_insert_of_mem (mem_erase.mpr ⟨hev,he⟩),heq⟩
        · have hqpv : q ∈ externalPrivateNeighbors G C v := by
            apply (mem_externalPrivateNeighbors G C v q).mpr
            refine ⟨hqC,hdq,?_⟩
            intro e he heq
            by_contra hev
            exact halt ⟨e,he,hev,heq⟩
          exact ⟨p,mem_insert_self _ _,hn q hqpv hqp⟩
      · exact ⟨d,mem_insert_of_mem (mem_erase.mpr ⟨hdv,hd⟩),hdq⟩
  have hc : D.card = C.card := by
    dsimp [D]
    rw [card_insert_of_notMem (fun h => hpC (mem_of_mem_erase h)),card_erase_of_mem hv]
    have hcpos := card_pos.mpr ⟨v,hv⟩
    omega
  have he : edgePairs G D = edgePairs G (C.erase v) := by
    apply edgePairs_insert_isolated
    intro d hd hadj
    exact (mem_erase.mp hd).1 (hpriv d (mem_of_mem_erase hd) hadj.symm)
  have hmin := hC.2 D hdom hc
  rw [he] at hmin
  have hlt := card_lt_card (edgePairs_erase_strict G hv hw hvw)
  omega

theorem least_edge_two_part_independent {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) {v : V} (hv : v ∈ K.C)
    (hd : 0 < degreeIn G K.C v) (ha : (K.part v).card = 2) :
    ∀ p ∈ K.part v, ∀ q ∈ K.part v, ¬ G.Adj p q := by
  classical
  have he := least_edge_allocation_two_part_private K hK hv hd ha
  obtain ⟨w,hw⟩ := card_pos.mp hd
  obtain ⟨hwC,hvw⟩ := mem_filter.mp hw
  intro p hp q hq hpq
  have hppriv : p ∈ externalPrivateNeighbors G K.C v := he.symm ▸ hp
  obtain ⟨r,hr,hrp,hpr⟩ := least_edge_private_nonneighbor G hK hv hwC hvw hppriv
  have hrP : r ∈ K.part v := he ▸ hr
  have hpqne : p ≠ q := hpq.ne
  have hpair : K.part v = {p,q} := by
    apply (eq_of_subset_of_card_le (insert_subset hp (singleton_subset_iff.mpr hq)) ?_).symm
    simp [ha,hpqne]
  rw [hpair] at hrP
  rcases mem_insert.mp hrP with h | h
  · exact hrp h
  · exact hpr ((mem_singleton.mp h).symm ▸ hpq)

theorem critical_positive_part_independent {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) {v : V}
    (hv : v ∈ criticalPositiveCore K) :
    ∀ p ∈ K.part v, ∀ q ∈ K.part v, ¬ G.Adj p q := by
  classical
  exact least_edge_two_part_independent K hK (mem_filter.mp hv).1
    (by rw [critical_positive_type K hK k hMax heq hv]; omega) (mem_filter.mp hv).2

end DirectionA
