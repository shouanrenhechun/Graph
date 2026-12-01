import DirectionA.HalfCoreBudget

namespace DirectionA
open Finset ForestBipartite DominationTransfer
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A concrete perfect matching represented by its partner map. Adjacency
implies no fixed points; involutivity gives the disjoint two-vertex pairs. -/
structure PerfectPairing (G : SimpleGraph V) where
  mate : V → V
  involutive : Function.Involutive mate
  adjacent : ∀ v, G.Adj v (mate v)

theorem pairing_no_fixed {G : SimpleGraph V} (M : PerfectPairing G) (v : V) : M.mate v ≠ v :=
  (M.adjacent v).ne.symm

theorem pairing_partial_card {G : SimpleGraph V} (M : PerfectPairing G) (S : Finset V)
    (hS : ∀ v ∈ S, M.mate v ∉ S) : 2 * S.card ≤ Fintype.card V := by
  classical
  have hd : Disjoint S (S.image M.mate) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨v, hv, he⟩ := mem_image.mp hy
    exact hS v hv (he.symm ▸ hx)
  have hc := card_le_univ (S ∪ S.image M.mate)
  rw [card_union_of_disjoint hd, card_image_of_injective _ M.involutive.injective] at hc
  omega

theorem degenerate_insert_nonneighbor {G : SimpleGraph V} {k : ℕ} {A : Finset V}
    (hA : DegenerateOn G k A) (v : V) (hv : ∀ a ∈ A, ¬ G.Adj a v) :
    DegenerateOn G k (insert v A) := by
  classical
  have hJ : ∀ x ∈ ({v} : Finset V), ∀ y ∈ ({v} : Finset V), ¬ G.Adj x y := by
    intro x hx y hy
    have hxv := mem_singleton.mp hx
    have hyv := mem_singleton.mp hy
    subst x; subst y
    exact G.loopless.irrefl v
  have hcross : ∀ a ∈ A, ∀ j ∈ ({v} : Finset V), ¬ G.Adj a j := by
    intro a ha j hj
    simpa only [mem_singleton.mp hj] using hv a ha
  simpa only [union_singleton] using degenerate_union_independent hA hJ hcross

/-- A4.3.1: any feasible prescribed set taking at most one endpoint per
matching edge extends to an actual k-degenerate dominating set of half size. -/
theorem pairing_forced_selection {G : SimpleGraph V} (M : PerfectPairing G) (k : ℕ)
    (S : Finset V) (hdeg : DegenerateOn G k S) (hS : ∀ v ∈ S, M.mate v ∉ S) :
    ∃ D : Finset V, S ⊆ D ∧ Dominates G D ∧ DegenerateOn G k D ∧
      (∀ v ∈ D, M.mate v ∉ D) ∧ 2 * D.card ≤ Fintype.card V := by
  classical
  let opts := (univ : Finset V).powerset.filter fun D =>
    S ⊆ D ∧ DegenerateOn G k D ∧ ∀ v ∈ D, M.mate v ∉ D
  have hmem : S ∈ opts := by
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), Subset.rfl, hdeg, hS⟩
  obtain ⟨D, hD, hmax⟩ := opts.exists_max_image Finset.card ⟨S, hmem⟩
  obtain ⟨hSD, hDdeg, hone⟩ := (mem_filter.mp hD).2
  refine ⟨D, hSD, ?_, hDdeg, hone, pairing_partial_card M D hone⟩
  intro v hvD
  by_contra hn
  push Not at hn
  have hmate : M.mate v ∉ D := by
    intro hm
    exact hn (M.mate v) hm (M.adjacent v).symm
  have hnew : insert v D ∈ opts := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (subset_univ _), hSD.trans (subset_insert _ _),
      degenerate_insert_nonneighbor hDdeg v hn, ?_⟩
    intro w hw hmw
    rcases mem_insert.mp hw with hwv | hw
    · subst w
      rcases mem_insert.mp hmw with he | hm
      · exact pairing_no_fixed M v he
      · exact hmate hm
    · rcases mem_insert.mp hmw with he | hm
      · have hwv : w = M.mate v := by
          have hh := congrArg M.mate he
          rw [M.involutive w] at hh
          exact hh
        exact hmate (hwv ▸ hw)
      · exact hone w hw hm
  have hc := hmax (insert v D) hnew
  rw [card_insert_of_notMem hvD] at hc
  omega

theorem pairing_forced_vertex {G : SimpleGraph V} (M : PerfectPairing G) (k : ℕ) (v : V) :
    ∃ D : Finset V, v ∈ D ∧ Dominates G D ∧ DegenerateOn G k D ∧
      (D.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 := by
  classical
  have hdeg : DegenerateOn G k ({v} : Finset V) := by
    simpa only [insert_empty_eq] using
      degenerate_insert_nonneighbor (degenerate_empty G k) v (by simp)
  have hone : ∀ w ∈ ({v} : Finset V), M.mate w ∉ ({v} : Finset V) := by
    intro w hw
    have he := mem_singleton.mp hw
    subst w
    simpa only [mem_singleton] using pairing_no_fixed M v
  obtain ⟨D, hsub, hdom, hDdeg, _, hc⟩ := pairing_forced_selection M k {v} hdeg hone
  refine ⟨D, hsub (mem_singleton_self _), hdom, hDdeg, ?_⟩
  have hcR : 2 * (D.card : ℝ) ≤ Fintype.card V := by exact_mod_cast hc
  linarith

end DirectionA
