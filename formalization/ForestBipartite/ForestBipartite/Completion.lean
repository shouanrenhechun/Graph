import ForestBipartite.Core

namespace ForestBipartite
open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem extend_oneEarlier (G : SimpleGraph V) (rank : V → ℕ)
    (C F : Finset V) (hFC : F ⊆ C) (hF : OneEarlier G rank F) :
    ∃ A : Finset V, F ⊆ A ∧ A ⊆ C ∧ OneEarlier G rank A ∧
      ∀ v ∈ C, v ∉ A → ∃ a ∈ A, G.Adj a v := by
  classical
  let good := C.powerset.filter fun A => F ⊆ A ∧ OneEarlier G rank A
  have hFgood : F ∈ good := by simp [good, hFC, hF]
  obtain ⟨A, hA, hmax⟩ := good.exists_max_image Finset.card ⟨F, hFgood⟩
  have hAC : A ⊆ C := mem_powerset.mp (mem_filter.mp hA).1
  have hFA := (mem_filter.mp hA).2.1
  have hAf := (mem_filter.mp hA).2.2
  refine ⟨A, hFA, hAC, hAf, ?_⟩
  intro v hvC hvA
  by_contra hn
  have hiso : ∀ a ∈ A, ¬ G.Adj v a := by
    intro a ha hva
    exact hn ⟨a, ha, hva.symm⟩
  have hins : insert v A ∈ good := by
    simp only [good, mem_filter, mem_powerset]
    exact ⟨insert_subset hvC hAC,
      hFA.trans (subset_insert _ _), oneEarlier_insert_isolated hAf hiso⟩
  have hm := hmax (insert v A) hins
  rw [card_insert_of_notMem hvA] at hm
  omega

theorem independent_completion (G : SimpleGraph V) (R : Finset V) :
    ∃ J : Finset V, J ⊆ R ∧
      (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) ∧
      ∀ v ∈ R, v ∉ J → ∃ j ∈ J, G.Adj j v := by
  classical
  let good := R.powerset.filter fun J => ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y
  have hempty : (∅ : Finset V) ∈ good := by simp [good]
  obtain ⟨J, hJ, hmax⟩ := good.exists_max_image Finset.card ⟨∅, hempty⟩
  have hJR : J ⊆ R := mem_powerset.mp (mem_filter.mp hJ).1
  have hind := (mem_filter.mp hJ).2
  refine ⟨J, hJR, hind, ?_⟩
  intro v hvR hvJ
  by_contra hn
  have hins : insert v J ∈ good := by
    simp only [good, mem_filter, mem_powerset]
    refine ⟨insert_subset hvR hJR, ?_⟩
    intro x hx y hy hxy
    rcases mem_insert.mp hx with rfl | hxJ <;>
      rcases mem_insert.mp hy with rfl | hyJ
    · exact hxy.ne rfl
    · exact hn ⟨y, hyJ, hxy.symm⟩
    · exact hn ⟨x, hxJ, hxy⟩
    · exact hind x hxJ y hyJ hxy
  have hm := hmax (insert v J) hins
  rw [card_insert_of_notMem hvJ] at hm
  omega

/-- The completion in paper §4 is an actual induced forest. The bound counts
each allocated external vertex only once. -/
theorem complete_core {G : SimpleGraph V} (K : Allocation G)
    (rank : V → ℕ) (hinj : Function.Injective rank)
    (A : Finset V) (hAC : A ⊆ K.C) (hA : OneEarlier G rank A)
    (hdom : ∀ v ∈ K.C, v ∉ A → ∃ a ∈ A, G.Adj a v) :
    ∃ D : Finset V, ForestDominating G D ∧
      (D.card : ℝ) ≤ (K.Q.card : ℝ) -
        ∑ a ∈ A, ((K.part a).card - (1 : ℝ)) := by
  classical
  let R := K.Q.filter fun q => ∀ a ∈ A, ¬ G.Adj a q
  obtain ⟨J, hJR, hJind, hJdom⟩ := independent_completion G R
  let D := A ∪ J
  have hRQ : R ⊆ K.Q := filter_subset _ _
  have hcross : ∀ a ∈ A, ∀ j ∈ J, ¬ G.Adj a j := by
    intro a ha j hj
    exact (mem_filter.mp (hJR hj)).2 a ha
  have hDdom : Dominates G D := by
    intro v hvD
    have hvA : v ∉ A := fun h => hvD (mem_union_left J h)
    have hvJ : v ∉ J := fun h => hvD (mem_union_right A h)
    have hvCQ : v ∈ K.C ∪ K.Q := by rw [K.union_eq]; exact mem_univ _
    rcases mem_union.mp hvCQ with hvC | hvQ
    · obtain ⟨a, ha, hav⟩ := hdom v hvC hvA
      exact ⟨a, mem_union_left J ha, hav⟩
    · by_cases hvR : v ∈ R
      · obtain ⟨j, hj, hjv⟩ := hJdom v hvR hvJ
        exact ⟨j, mem_union_right A hj, hjv⟩
      · have hn : ¬ ∀ a ∈ A, ¬ G.Adj a v := by
          intro hn
          exact hvR (mem_filter.mpr ⟨hvQ, hn⟩)
        push_neg at hn
        obtain ⟨a, ha, hav⟩ := hn
        exact ⟨a, mem_union_left J ha, hav⟩
  have hDforest : ForestOn G D :=
    oneEarlier_forest hinj (oneEarlier_union_independent hA hJind hcross)
  have hcovered : A.biUnion K.part ⊆ K.Q \ R := by
    intro q hq
    obtain ⟨a, ha, hqa⟩ := mem_biUnion.mp hq
    refine mem_sdiff.mpr ⟨K.part_subset a (hAC ha) hqa, ?_⟩
    intro hqR
    exact (mem_filter.mp hqR).2 a ha (K.part_adj a (hAC ha) q hqa)
  have hsum : (A.biUnion K.part).card = ∑ a ∈ A, (K.part a).card :=
    card_biUnion (by
      intro a ha b hb hab
      exact K.part_disjoint a (hAC ha) b (hAC hb) hab)
  have hpay : R.card + ∑ a ∈ A, (K.part a).card ≤ K.Q.card := by
    have hle := card_le_card hcovered
    rw [hsum] at hle
    have heq := card_sdiff_add_card_eq_card hRQ
    omega
  have hDcard := card_union_le A J
  have hJcard := card_le_card hJR
  have hn : D.card + ∑ a ∈ A, (K.part a).card ≤ A.card + K.Q.card := by
    dsimp [D]
    omega
  have hr : (D.card : ℝ) + ∑ a ∈ A, ((K.part a).card : ℝ) ≤
      (A.card : ℝ) + (K.Q.card : ℝ) := by exact_mod_cast hn
  refine ⟨D, ⟨hDdom, hDforest⟩, ?_⟩
  rw [sum_sub_distrib]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  linarith

end ForestBipartite
