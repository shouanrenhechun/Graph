import ForestBipartite.Basic

/-!
# A dominating core with external private neighbours

An equivalent route to paper Lemma 2.1 avoids an augmenting-path library:
among minimum dominating sets maximize the number of internal ordered edges.
Every selected vertex then has an external private neighbour. These neighbours
are distinct, so they give the required matching into the complement.
-/

namespace ForestBipartite
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def edgePairs (G : SimpleGraph V) (C : Finset V) : Finset (V × V) :=
  by classical exact (C ×ˢ C).filter fun e => G.Adj e.1 e.2

theorem exists_private_core (G : SimpleGraph V) (hno : NoIsolates G) :
    ∃ C : Finset V, Dominates G C ∧
      ∀ c ∈ C, ∃ q ∉ C, G.Adj c q ∧
        ∀ d ∈ C, G.Adj d q → d = c := by
  classical
  let doms := (univ : Finset V).powerset.filter (Dominates G)
  have huniv : (univ : Finset V) ∈ doms := by
    simp [doms, Dominates]
  obtain ⟨C₀, hC₀, hmin₀⟩ := doms.exists_min_image Finset.card ⟨univ, huniv⟩
  let opts := doms.filter fun D => D.card = C₀.card
  have hC₀opt : C₀ ∈ opts := by simp [opts, hC₀]
  obtain ⟨C, hC, hmax⟩ := opts.exists_max_image
    (fun D => (edgePairs G D).card) ⟨C₀, hC₀opt⟩
  have hCdom : Dominates G C := (mem_filter.mp (mem_filter.mp hC).1).2
  have hcardC : C.card = C₀.card := (mem_filter.mp hC).2
  have hmin : ∀ D, Dominates G D → C.card ≤ D.card := by
    intro D hD
    rw [hcardC]
    exact hmin₀ D (by simp [doms, hD])
  refine ⟨C, hCdom, ?_⟩
  intro c hc
  by_contra hpriv
  have halt : ∀ q ∉ C, G.Adj c q → ∃ d ∈ C, G.Adj d q ∧ d ≠ c := by
    intro q hq hcq
    by_contra hd
    push_neg at hd
    apply hpriv
    refine ⟨q, hq, hcq, ?_⟩
    intro d hdC hdq
    exact hd d hdC hdq
  have hiso : ∀ d ∈ C, ¬ G.Adj c d := by
    intro d hd hcd
    have hdel : Dominates G (C.erase c) := by
      intro v hv
      by_cases hvc : v = c
      · subst v
        exact ⟨d, mem_erase.mpr ⟨hcd.ne.symm, hd⟩, hcd.symm⟩
      · have hvC : v ∉ C := fun hvC => hv (mem_erase.mpr ⟨hvc, hvC⟩)
        obtain ⟨u, hu, huv⟩ := hCdom v hvC
        by_cases huc : u = c
        · subst u
          obtain ⟨z, hz, hzv, hzc⟩ := halt v hvC huv
          exact ⟨z, mem_erase.mpr ⟨hzc, hz⟩, hzv⟩
        · exact ⟨u, mem_erase.mpr ⟨huc, hu⟩, huv⟩
    have hm := hmin (C.erase c) hdel
    have he := card_erase_of_mem hc
    have hp : 0 < C.card := card_pos.mpr ⟨c, hc⟩
    omega
  obtain ⟨q, hcq⟩ := hno c
  have hqC : q ∉ C := fun hq => hiso q hq hcq
  obtain ⟨d, hd, hdq, hdc⟩ := halt q hqC hcq
  let E := insert q (C.erase c)
  have hEdom : Dominates G E := by
    intro v hv
    have hvErase : v ∉ C.erase c := fun h => hv (mem_insert_of_mem h)
    by_cases hvc : v = c
    · subst v
      exact ⟨q, mem_insert_self _ _, hcq.symm⟩
    · have hvC : v ∉ C := fun h => hvErase (mem_erase.mpr ⟨hvc, h⟩)
      obtain ⟨u, hu, huv⟩ := hCdom v hvC
      by_cases huc : u = c
      · subst u
        obtain ⟨z, hz, hzv, hzc⟩ := halt v hvC huv
        exact ⟨z, mem_insert_of_mem (mem_erase.mpr ⟨hzc, hz⟩), hzv⟩
      · exact ⟨u, mem_insert_of_mem (mem_erase.mpr ⟨huc, hu⟩), huv⟩
  have hEcard : E.card = C.card := by
    dsimp [E]
    rw [card_insert_of_notMem (fun h => hqC (mem_of_mem_erase h)), card_erase_of_mem hc]
    have : 0 < C.card := card_pos.mpr ⟨c, hc⟩
    omega
  have hsub : edgePairs G C ⊆ edgePairs G E := by
    intro e he
    obtain ⟨heC, hadj⟩ := mem_filter.mp he
    obtain ⟨hu, hv⟩ := mem_product.mp heC
    have huc : e.1 ≠ c := by
      intro h
      exact hiso e.2 hv (h ▸ hadj)
    have hvc : e.2 ≠ c := by
      intro h
      exact hiso e.1 hu (h ▸ hadj.symm)
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_insert_of_mem (mem_erase.mpr ⟨huc, hu⟩),
       mem_insert_of_mem (mem_erase.mpr ⟨hvc, hv⟩)⟩, hadj⟩
  have hnew : (q, d) ∈ edgePairs G E := by
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_insert_self _ _, mem_insert_of_mem (mem_erase.mpr ⟨hdc, hd⟩)⟩, hdq.symm⟩
  have hnot : (q, d) ∉ edgePairs G C := by
    intro h
    exact hqC (mem_product.mp (mem_filter.mp h).1).1
  have hstrict : edgePairs G C ⊂ edgePairs G E := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨hsub, ?_⟩
    intro heq
    exact hnot (heq ▸ hnew)
  have hEopt : E ∈ opts := by
    simp [opts, doms, hEdom, hEcard, hcardC]
  have hm := hmax E hEopt
  have hl := card_lt_card hstrict
  omega

structure Allocation (G : SimpleGraph V) where
  C : Finset V
  Q : Finset V
  part : V → Finset V
  disjoint : Disjoint C Q
  union_eq : C ∪ Q = univ
  dominates : Dominates G C
  part_nonempty : ∀ c ∈ C, (part c).Nonempty
  part_subset : ∀ c ∈ C, part c ⊆ Q
  part_adj : ∀ c ∈ C, ∀ q ∈ part c, G.Adj c q
  part_disjoint : ∀ c ∈ C, ∀ d ∈ C, c ≠ d → Disjoint (part c) (part d)
  cover : C.biUnion part = Q

theorem exists_allocation (G : SimpleGraph V) (hno : NoIsolates G) :
    Nonempty (Allocation G) := by
  classical
  obtain ⟨C, hdom, hpriv⟩ := exists_private_core G hno
  let Q := (univ : Finset V) \ C
  let f : V → V := fun q => if h : q ∉ C then Classical.choose (hdom q h) else q
  have hf : ∀ q ∉ C, f q ∈ C ∧ G.Adj (f q) q := by
    intro q hq
    dsimp [f]
    rw [dif_pos hq]
    exact Classical.choose_spec (hdom q hq)
  let P : V → Finset V := fun c => Q.filter fun q => f q = c
  refine ⟨⟨C, Q, P, ?_, ?_, hdom, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact disjoint_sdiff_self_right
  · ext v
    simp [Q]
  · intro c hc
    obtain ⟨q, hq, hcq, hprivate⟩ := hpriv c hc
    have hfc : f q = c := hprivate (f q) (hf q hq).1 (hf q hq).2
    exact ⟨q, by simp [P, Q, hq, hfc]⟩
  · intro c hc
    exact filter_subset _ _
  · intro c hc q hq
    have hqQ := (mem_filter.mp hq).1
    have hfc := (mem_filter.mp hq).2
    have hqC : q ∉ C := (mem_sdiff.mp hqQ).2
    exact hfc ▸ (hf q hqC).2
  · intro c hc d hd hcd
    apply disjoint_left.mpr
    intro q hqc hqd
    exact hcd ((mem_filter.mp hqc).2.symm.trans (mem_filter.mp hqd).2)
  · ext q
    constructor
    · intro h
      obtain ⟨c, hc, hq⟩ := mem_biUnion.mp h
      exact (mem_filter.mp hq).1
    · intro hq
      have hqC : q ∉ C := (mem_sdiff.mp hq).2
      exact mem_biUnion.mpr ⟨f q, (hf q hqC).1, by simp [P, hq]⟩

namespace Allocation

variable {G : SimpleGraph V} (K : Allocation G)

theorem sum_parts : ∑ c ∈ K.C, (K.part c).card = K.Q.card := by
  classical
  rw [← K.cover]
  exact (card_biUnion (by
    intro c hc d hd hcd
    exact K.part_disjoint c hc d hd hcd)).symm

theorem vertex_count : Fintype.card V = ∑ c ∈ K.C, ((K.part c).card + 1) := by
  classical
  have hcard : K.C.card + K.Q.card = Fintype.card V := by
    rw [← card_union_of_disjoint K.disjoint, K.union_eq, card_univ]
  rw [sum_add_distrib, K.sum_parts]
  simp
  omega

theorem local_degree_bound (Δ : ℕ) (hΔ : MaxDegreeLE G Δ) :
    ∀ c ∈ K.C, degreeIn G K.C c + (K.part c).card ≤ Δ := by
  classical
  intro c hc
  have hd : Disjoint (neighbors G K.C c) (K.part c) :=
    Disjoint.mono (filter_subset _ _) (K.part_subset c hc) K.disjoint
  have hs : neighbors G K.C c ∪ K.part c ⊆ neighbors G univ c := by
    intro q hq
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hq with hq | hq
    · exact (mem_filter.mp hq).2
    · exact K.part_adj c hc q hq
  have hb := card_le_card hs
  rw [card_union_of_disjoint hd] at hb
  exact hb.trans (hΔ c)

end Allocation

end ForestBipartite
