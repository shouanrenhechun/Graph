import DirectionA.OutsideEdges

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_maximum_dominating_core {G : SimpleGraph V} (K : Allocation G) (k : ℕ) :
    ∃ A : Finset V, A ⊆ K.C ∧ DegenerateOn G k A ∧
      (∀ v ∈ K.C, v ∉ A → ∃ a ∈ A, G.Adj a v) ∧
      (∑ a ∈ A, ((K.part a).card - (1 : ℝ))) = allocationBeta K k := by
  classical
  obtain ⟨F, hFC, hF, hweight⟩ := beta_attained K.C (DegenerateOn G k) (degenerate_empty G k)
    (fun v => (K.part v).card - (1 : ℝ))
  obtain ⟨A, hFA, hAC, hA, hdom⟩ := extend_property (DegenerateOn G k) (degenerate_closed G k)
    K.C F hFC hF
  have hmon : (∑ v ∈ F, ((K.part v).card - (1 : ℝ))) ≤
      ∑ v ∈ A, ((K.part v).card - (1 : ℝ)) := by
    apply sum_le_sum_of_subset_of_nonneg hFA
    intro v hv _
    have hh : (1 : ℝ) ≤ (K.part v).card := by exact_mod_cast card_pos.mpr (K.part_nonempty v (hAC hv))
    linarith
  have hmem : A ∈ feasibleSelections K.C (DegenerateOn G k) := by
    simp only [feasibleSelections, mem_filter, mem_powerset]
    exact ⟨hAC, hA⟩
  have hupper : (∑ a ∈ A, ((K.part a).card - (1 : ℝ))) ≤ allocationBeta K k :=
    Finset.le_sup' (fun F : Finset V => ∑ v ∈ F, ((K.part v).card - (1 : ℝ))) hmem
  change (∑ v ∈ F, ((K.part v).card - (1 : ℝ))) = allocationBeta K k at hweight
  rw [hweight] at hmon
  exact ⟨A, hAC, hA, hdom, le_antisymm hupper hmon⟩

def DisjointEdgeEndpoints (M : Finset (V × V)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint ({e.1, e.2} : Finset V) {f.1, f.2}

/-- Every independent set misses a distinct vertex of each matching edge.
All vertices are counted in the actual uncovered set R. -/
theorem independent_matching_saving (G : SimpleGraph V) (R J : Finset V)
    (hJR : J ⊆ R) (hJ : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y)
    (M : Finset (V × V)) (hM : DisjointEdgeEndpoints M)
    (hedge : ∀ e ∈ M, G.Adj e.1 e.2)
    (hR : ∀ e ∈ M, e.1 ∈ R ∧ e.2 ∈ R) : J.card + M.card ≤ R.card := by
  classical
  let pick : V × V → V := fun e => if e.1 ∈ J then e.2 else e.1
  have hp : ∀ e ∈ M, pick e ∈ R \ J ∧ pick e ∈ ({e.1, e.2} : Finset V) := by
    intro e he
    dsimp [pick]
    by_cases hj : e.1 ∈ J
    · rw [if_pos hj]
      exact ⟨mem_sdiff.mpr ⟨(hR e he).2, fun hh => hJ _ hj _ hh (hedge e he)⟩, by simp⟩
    · rw [if_neg hj]
      exact ⟨mem_sdiff.mpr ⟨(hR e he).1, hj⟩, by simp⟩
  have hinj : Set.InjOn pick (M : Set (V × V)) := by
    intro e he f hf heq
    by_contra hne
    exact disjoint_left.mp (hM e he f hf hne) (hp e he).2 (heq.symm ▸ (hp f hf).2)
  have hsub : M.image pick ⊆ R \ J := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    exact (hp e he).1
  have hh := card_le_card hsub
  rw [card_image_of_injOn hinj] at hh
  have hcard := card_sdiff_add_card_eq_card hJR
  omega

/-- Transfer with all uncovered matching savings, rather than only a
single-edge strict inequality. -/
theorem complete_property_matching {G : SimpleGraph V} (K : Allocation G)
    (P : Finset V → Prop) (hP : ClosedUnderIsolated G P)
    (A : Finset V) (hAC : A ⊆ K.C) (hA : P A)
    (hdom : ∀ v ∈ K.C, v ∉ A → ∃ a ∈ A, G.Adj a v)
    (M : Finset (V × V)) (hM : DisjointEdgeEndpoints M)
    (hedge : ∀ e ∈ M, G.Adj e.1 e.2)
    (hQ : ∀ e ∈ M, e.1 ∈ K.Q ∧ e.2 ∈ K.Q)
    (huncovered : ∀ e ∈ M, ∀ a ∈ A, ¬ G.Adj a e.1 ∧ ¬ G.Adj a e.2) :
    ∃ D : Finset V, Dominates G D ∧ P D ∧
      (D.card : ℝ) ≤ (K.Q.card : ℝ) - ∑ a ∈ A, ((K.part a).card - (1 : ℝ)) - M.card := by
  classical
  let R := K.Q.filter fun q => ∀ a ∈ A, ¬ G.Adj a q
  obtain ⟨J, hJR, hJind, hJdom⟩ := independent_completion G R
  let D := A ∪ J
  have hRQ : R ⊆ K.Q := filter_subset _ _
  have hMR : ∀ e ∈ M, e.1 ∈ R ∧ e.2 ∈ R := by
    intro e he
    exact ⟨mem_filter.mpr ⟨(hQ e he).1, fun a ha => (huncovered e he a ha).1⟩,
      mem_filter.mpr ⟨(hQ e he).2, fun a ha => (huncovered e he a ha).2⟩⟩
  have hsave := independent_matching_saving G R J hJR hJind M hM hedge hMR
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
      · have hn : ¬ ∀ a ∈ A, ¬ G.Adj a v := fun hn => hvR (mem_filter.mpr ⟨hvQ, hn⟩)
        push Not at hn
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
    card_biUnion (by intro a ha b hb hab; exact K.part_disjoint a (hAC ha) b (hAC hb) hab)
  have hpay : R.card + ∑ a ∈ A, (K.part a).card ≤ K.Q.card := by
    have hh := card_le_card hcovered
    rw [hsum] at hh
    have he := card_sdiff_add_card_eq_card hRQ
    omega
  have hDcard := card_union_le A J
  have hn : D.card + M.card + ∑ a ∈ A, (K.part a).card ≤ A.card + K.Q.card := by
    dsimp [D]
    omega
  have hr : (D.card : ℝ) + M.card + ∑ a ∈ A, ((K.part a).card : ℝ) ≤
      (A.card : ℝ) + (K.Q.card : ℝ) := by exact_mod_cast hn
  refine ⟨D, hDdom, hPD, ?_⟩
  rw [sum_sub_distrib]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  linarith

/-- Deterministic graph-theoretic counterpart of A3.O.15: an actual
maximum-weight core selection pays all its uncovered matching edges. -/
theorem deficit_pays_matching {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (A : Finset V) (hAC : A ⊆ K.C) (hA : DegenerateOn G k A)
    (hdom : ∀ v ∈ K.C, v ∉ A → ∃ a ∈ A, G.Adj a v)
    (hweight : (∑ a ∈ A, ((K.part a).card - (1 : ℝ))) = allocationBeta K k)
    (M : Finset (V × V)) (hM : DisjointEdgeEndpoints M)
    (hedge : ∀ e ∈ M, G.Adj e.1 e.2)
    (hQ : ∀ e ∈ M, e.1 ∈ K.Q ∧ e.2 ∈ K.Q)
    (huncovered : ∀ e ∈ M, ∀ a ∈ A, ¬ G.Adj a e.1 ∧ ¬ G.Adj a e.2) :
    (∑ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v)) +
      selectionGap K k + M.card ≤ deficit G Δ k := by
  obtain ⟨D, hD, hdeg, hc⟩ := complete_property_matching K (DegenerateOn G k) (degenerate_closed G k)
    A hAC hA hdom M hM hedge hQ huncovered
  have hγ : (gammaK G k : ℝ) ≤ D.card := by
    exact_mod_cast gamma_le G (DegenerateOn G k) (exists_degenerate_dominating G k) hD hdeg
  rw [hweight] at hc
  rw [allocation_loss_identity]
  unfold deficit selectionGap
  linarith

end DirectionA
