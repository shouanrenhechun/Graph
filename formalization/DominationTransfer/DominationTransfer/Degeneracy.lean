import ForestBipartite.Core
import ForestBipartite.Completion
import ForestBipartite.RankProbability

namespace DominationTransfer
open Finset ForestBipartite
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The paper's actual induced-subgraph definition of k-degeneracy. -/
def DegenerateOn (G : SimpleGraph V) (k : ℕ) (D : Finset V) : Prop :=
  ∀ S ⊆ D, S.Nonempty → ∃ v ∈ S, degreeIn G S v ≤ k

/-- A concrete order with at most k earlier selected neighbours. -/
def OrderedOn (G : SimpleGraph V) (k : ℕ) (rank : V → ℕ) (D : Finset V) : Prop :=
  ∀ v ∈ D, before (neighbors G D v) rank v ≤ k

theorem degenerate_mono {G : SimpleGraph V} {k : ℕ} {A B : Finset V}
    (hB : DegenerateOn G k B) (hAB : A ⊆ B) : DegenerateOn G k A := by
  intro S hS hne
  exact hB S (hS.trans hAB) hne

theorem degenerate_empty (G : SimpleGraph V) (k : ℕ) : DegenerateOn G k ∅ := by
  intro S hS hne
  have : S = ∅ := subset_empty.mp hS
  simpa [this] using hne

theorem ordered_degenerate {G : SimpleGraph V} {k : ℕ} {rank : V → ℕ}
    (hinj : Function.Injective rank) {D : Finset V} (hD : OrderedOn G k rank D) :
    DegenerateOn G k D := by
  classical
  intro S hSD hSne
  obtain ⟨v, hv, hmax⟩ := S.exists_max_image rank hSne
  refine ⟨v, hv, ?_⟩
  have hsub : neighbors G S v ⊆ (neighbors G D v).filter (fun u => rank u < rank v) := by
    intro u hu
    have huS := (mem_filter.mp hu).1
    have hvu := (mem_filter.mp hu).2
    have hr : rank u < rank v := lt_of_le_of_ne (hmax u huS)
      (fun he => hvu.ne (hinj he).symm)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hSD huS, hvu⟩, hr⟩
  exact (card_le_card hsub).trans (hD v (hSD hv))

theorem exists_order_of_degenerate (G : SimpleGraph V) (k : ℕ) (D : Finset V)
    (hD : DegenerateOn G k D) :
    ∃ rank : V → ℕ, Function.Injective rank ∧ OrderedOn G k rank D := by
  classical
  revert hD
  refine Finset.strongInductionOn D ?_
  intro D ih hD
  by_cases hne : D.Nonempty
  · obtain ⟨v, hv, hvdeg⟩ := hD D (subset_refl _) hne
    obtain ⟨rank, hinj, hord⟩ := ih (D.erase v) (erase_ssubset hv)
      (degenerate_mono hD (erase_subset _ _))
    let M := ∑ u : V, (rank u + 1)
    have hM : ∀ u, rank u < M := by
      intro u
      have hh := single_le_sum (fun x (_ : x ∈ (univ : Finset V)) => Nat.zero_le (rank x + 1))
        (mem_univ u)
      change rank u + 1 ≤ M at hh
      omega
    let r : V → ℕ := fun u => if u = v then M else rank u
    have hrinj : Function.Injective r := by
      intro x y hxy
      by_cases hx : x = v <;> by_cases hy : y = v
      · exact hx.trans hy.symm
      · subst x
        have he : M = rank y := by simpa [r, hy] using hxy
        have hh := hM y
        omega
      · subst y
        have he : rank x = M := by simpa [r, hx] using hxy
        have hh := hM x
        omega
      · apply hinj
        simpa [r, hx, hy] using hxy
    refine ⟨r, hrinj, ?_⟩
    intro x hx
    by_cases hxv : x = v
    · subst x
      exact (card_le_card (filter_subset _ _)).trans hvdeg
    · have hsub : (neighbors G D x).filter (fun u => r u < r x) ⊆
          (neighbors G (D.erase v) x).filter (fun u => rank u < rank x) := by
        intro u hu
        obtain ⟨huD, hxu⟩ := mem_filter.mp (mem_filter.mp hu).1
        have hrux := (mem_filter.mp hu).2
        have huv : u ≠ v := by
          intro he
          subst u
          have hh := hM x
          simp only [r, if_pos rfl, if_neg hxv] at hrux
          omega
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨huv, huD⟩, hxu⟩,
          by simpa [r, huv, hxv] using hrux⟩
      exact (card_le_card hsub).trans (hord x (mem_erase.mpr ⟨hxv, hx⟩))
  · have he : D = ∅ := not_nonempty_iff_eq_empty.mp hne
    refine ⟨orderRank (Fintype.equivFin V), orderRank_injective _, ?_⟩
    simp [he, OrderedOn]

theorem degenerate_iff_order (G : SimpleGraph V) (k : ℕ) (D : Finset V) :
    DegenerateOn G k D ↔
      ∃ rank : V → ℕ, Function.Injective rank ∧ OrderedOn G k rank D :=
  ⟨exists_order_of_degenerate G k D, by
    rintro ⟨rank, hinj, hord⟩
    exact ordered_degenerate hinj hord⟩

theorem degenerate_union_independent {G : SimpleGraph V} {k : ℕ} {A J : Finset V}
    (hA : DegenerateOn G k A)
    (hJ : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y)
    (hcross : ∀ a ∈ A, ∀ j ∈ J, ¬ G.Adj a j) : DegenerateOn G k (A ∪ J) := by
  classical
  intro S hS hSne
  by_cases hj : ∃ j ∈ S, j ∈ J
  · obtain ⟨j, hjS, hjJ⟩ := hj
    refine ⟨j, hjS, ?_⟩
    have he : neighbors G S j = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro u hu
      have huS := (mem_filter.mp hu).1
      have hju := (mem_filter.mp hu).2
      rcases mem_union.mp (hS huS) with huA | huJ
      · exact hcross u huA j hjJ hju.symm
      · exact hJ j hjJ u huJ hju
    simp [degreeIn, he]
  · have hSA : S ⊆ A := by
      intro u hu
      rcases mem_union.mp (hS hu) with huA | huJ
      · exact huA
      · exact (hj ⟨u, hu, huJ⟩).elim
    exact hA S hSA hSne

/-- This is exactly the prohibition of a clique on k+2 vertices (and hence
also of any larger clique), expressed without a graph-isomorphism interface. -/
def CliqueBound (G : SimpleGraph V) (k : ℕ) (D : Finset V) : Prop :=
  ∀ T ⊆ D, (∀ x ∈ T, ∀ y ∈ T, x ≠ y → G.Adj x y) → T.card ≤ k + 1

theorem degenerate_cliqueBound {G : SimpleGraph V} {k : ℕ} {D : Finset V}
    (hD : DegenerateOn G k D) : CliqueBound G k D := by
  classical
  intro T hT hclique
  by_cases hne : T.Nonempty
  · obtain ⟨v, hv, hdeg⟩ := hD T hT hne
    have he : neighbors G T v = T.erase v := by
      ext u
      simp only [neighbors, mem_filter, mem_erase]
      constructor
      · rintro ⟨hu, hadj⟩
        exact ⟨hadj.ne.symm, hu⟩
      · rintro ⟨hne, hu⟩
        exact ⟨hu, hclique v hv u hu hne.symm⟩
    change (neighbors G T v).card ≤ k at hdeg
    rw [he, card_erase_of_mem hv] at hdeg
    have hpos : 0 < T.card := card_pos.mpr hne
    omega
  · have he : T = ∅ := not_nonempty_iff_eq_empty.mp hne
    simp [he]

end DominationTransfer
