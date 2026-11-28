import DominationTransfer.Degeneracy

namespace DominationTransfer
open Finset ForestBipartite
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Adding a disjoint independent set with no cross edges preserves P.
There is deliberately no hereditary assumption here. -/
def ClosedUnderIsolated (G : SimpleGraph V) (P : Finset V → Prop) : Prop :=
  P ∅ ∧ ∀ A J : Finset V, P A → Disjoint A J →
    (∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) →
    (∀ a ∈ A, ∀ j ∈ J, ¬ G.Adj a j) → P (A ∪ J)

theorem degenerate_closed (G : SimpleGraph V) (k : ℕ) :
    ClosedUnderIsolated G (DegenerateOn G k) :=
  ⟨degenerate_empty G k, fun _ _ hA _ hJ hc => degenerate_union_independent hA hJ hc⟩

/-- Unique ownership and independent completion, for any valid core set A. -/
theorem complete_property {G : SimpleGraph V} (K : Allocation G)
    (P : Finset V → Prop) (hP : ClosedUnderIsolated G P)
    (A : Finset V) (hAC : A ⊆ K.C) (hA : P A)
    (hdom : ∀ v ∈ K.C, v ∉ A → ∃ a ∈ A, G.Adj a v) :
    ∃ D : Finset V, Dominates G D ∧ P D ∧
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
  have hPD : P D := hP.2 A J hA
    (Disjoint.mono hAC (hJR.trans hRQ) K.disjoint) hJind hcross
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
  refine ⟨D, hDdom, hPD, ?_⟩
  rw [sum_sub_distrib]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  linarith


theorem extend_property {G : SimpleGraph V} (P : Finset V → Prop)
    (hP : ClosedUnderIsolated G P) (C F : Finset V) (hFC : F ⊆ C) (hF : P F) :
    ∃ A : Finset V, F ⊆ A ∧ A ⊆ C ∧ P A ∧
      ∀ v ∈ C, v ∉ A → ∃ a ∈ A, G.Adj a v := by
  classical
  let good := C.powerset.filter fun A => F ⊆ A ∧ P A
  have hFgood : F ∈ good := by simp [good, hFC, hF]
  obtain ⟨A, hA, hmax⟩ := good.exists_max_image Finset.card ⟨F, hFgood⟩
  have hAC : A ⊆ C := mem_powerset.mp (mem_filter.mp hA).1
  have hFA := (mem_filter.mp hA).2.1
  have hPA := (mem_filter.mp hA).2.2
  refine ⟨A, hFA, hAC, hPA, ?_⟩
  intro v hvC hvA
  by_contra hn
  have hcross : ∀ a ∈ A, ∀ j ∈ ({v} : Finset V), ¬ G.Adj a j := by
    intro a ha j hj
    have hjv := mem_singleton.mp hj
    subst j
    exact fun hadj => hn ⟨a, ha, hadj⟩
  have hsingle : ∀ x ∈ ({v} : Finset V), ∀ y ∈ ({v} : Finset V), ¬ G.Adj x y := by
    intro x hx y hy hadj
    have hxv := mem_singleton.mp hx
    have hyv := mem_singleton.mp hy
    exact hadj.ne (hxv.trans hyv.symm)
  have hins : P (insert v A) := by
    have hu := hP.2 A {v} hPA (by simp [hvA]) hsingle hcross
    simpa only [union_singleton] using hu
  have hgood : insert v A ∈ good := by
    simp only [good, mem_filter, mem_powerset]
    exact ⟨insert_subset hvC hAC, hFA.trans (subset_insert _ _), hins⟩
  have hm := hmax (insert v A) hgood
  rw [card_insert_of_notMem hvA] at hm
  omega

/-- The constructive transfer inequality for any feasible weighted selection. -/
theorem transfer_selection {G : SimpleGraph V} (K : Allocation G)
    (P : Finset V → Prop) (hP : ClosedUnderIsolated G P)
    (F : Finset V) (hFC : F ⊆ K.C) (hF : P F) :
    ∃ D : Finset V, Dominates G D ∧ P D ∧
      (D.card : ℝ) ≤ (K.Q.card : ℝ) -
        ∑ v ∈ F, ((K.part v).card - (1 : ℝ)) := by
  classical
  obtain ⟨A, hFA, hAC, hA, hdom⟩ := extend_property P hP K.C F hFC hF
  obtain ⟨D, hD, hPD, hcard⟩ := complete_property K P hP A hAC hA hdom
  have hw : (∑ v ∈ F, ((K.part v).card - (1 : ℝ))) ≤
      ∑ v ∈ A, ((K.part v).card - (1 : ℝ)) := by
    apply sum_le_sum_of_subset_of_nonneg hFA
    intro v hv hnot
    have hc : 1 ≤ (K.part v).card := card_pos.mpr (K.part_nonempty v (hAC hv))
    have hcr : (1 : ℝ) ≤ (K.part v).card := by exact_mod_cast hc
    linarith
  exact ⟨D, hD, hPD, by linarith⟩

noncomputable def feasibleSelections (C : Finset V) (P : Finset V → Prop) : Finset (Finset V) := by
  classical exact C.powerset.filter P

theorem feasibleSelections_nonempty (C : Finset V) (P : Finset V → Prop) (hP : P ∅) :
    (feasibleSelections C P).Nonempty := by
  classical exact ⟨∅, by simp [feasibleSelections, hP]⟩

noncomputable def beta (C : Finset V) (P : Finset V → Prop) (hP : P ∅) (w : V → ℝ) : ℝ :=
  (feasibleSelections C P).sup' (feasibleSelections_nonempty C P hP) (fun F => ∑ v ∈ F, w v)

theorem beta_attained (C : Finset V) (P : Finset V → Prop) (hP : P ∅) (w : V → ℝ) :
    ∃ F : Finset V, F ⊆ C ∧ P F ∧ ∑ v ∈ F, w v = beta C P hP w := by
  classical
  obtain ⟨F, hF, hmax⟩ := (feasibleSelections C P).exists_max_image
    (fun F => ∑ v ∈ F, w v) (feasibleSelections_nonempty C P hP)
  refine ⟨F, mem_powerset.mp (mem_filter.mp hF).1, (mem_filter.mp hF).2, ?_⟩
  unfold beta
  apply le_antisymm
  · exact Finset.le_sup' (fun F : Finset V => ∑ v ∈ F, w v) hF
  · exact Finset.sup'_le _ (fun F : Finset V => ∑ v ∈ F, w v) hmax

/-- Paper Theorem 3.1, with beta defined by its actual finite maximum. -/
theorem transfer_beta {G : SimpleGraph V} (K : Allocation G)
    (P : Finset V → Prop) (hP : ClosedUnderIsolated G P) :
    ∃ D : Finset V, Dominates G D ∧ P D ∧
      (D.card : ℝ) ≤ (K.Q.card : ℝ) -
        beta K.C P hP.1 (fun v => (K.part v).card - (1 : ℝ)) := by
  obtain ⟨F, hFC, hPF, hbeta⟩ := beta_attained K.C P hP.1
    (fun v => (K.part v).card - (1 : ℝ))
  obtain ⟨D, hD, hPD, hcard⟩ := transfer_selection K P hP F hFC hPF
  exact ⟨D, hD, hPD, by rwa [hbeta] at hcard⟩

end DominationTransfer
