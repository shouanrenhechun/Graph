import DirectionA.BlockSelection

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An uncovered external edge makes independent completion save at least
one vertex. This strengthens the non-strict transfer bound. -/
theorem complete_property_strict_edge {G : SimpleGraph V} (K : Allocation G)
    (P : Finset V → Prop) (hP : ClosedUnderIsolated G P)
    (A : Finset V) (hAC : A ⊆ K.C) (hA : P A)
    (hdom : ∀ v ∈ K.C, v ∉ A → ∃ a ∈ A, G.Adj a v)
    {x y : V} (hxQ : x ∈ K.Q) (hyQ : y ∈ K.Q) (hxy : G.Adj x y)
    (hx : ∀ a ∈ A, ¬ G.Adj a x) (hy : ∀ a ∈ A, ¬ G.Adj a y) :
    ∃ D : Finset V, Dominates G D ∧ P D ∧
      (D.card : ℝ) < (K.Q.card : ℝ) - ∑ a ∈ A, ((K.part a).card - (1 : ℝ)) := by
  classical
  let R := K.Q.filter fun q => ∀ a ∈ A, ¬ G.Adj a q
  obtain ⟨J, hJR, hJind, hJdom⟩ := independent_completion G R
  let D := A ∪ J
  have hRQ : R ⊆ K.Q := filter_subset _ _
  have hxR : x ∈ R := mem_filter.mpr ⟨hxQ, hx⟩
  have hyR : y ∈ R := mem_filter.mpr ⟨hyQ, hy⟩
  have hJne : J ≠ R := by
    intro he
    exact hJind x (he.symm ▸ hxR) y (he.symm ▸ hyR) hxy
  have hJlt : J.card < R.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hJR, hJne⟩)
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
  have hn : D.card + ∑ a ∈ A, (K.part a).card < A.card + K.Q.card := by
    dsimp [D]
    omega
  have hr : (D.card : ℝ) + ∑ a ∈ A, ((K.part a).card : ℝ) <
      (A.card : ℝ) + (K.Q.card : ℝ) := by exact_mod_cast hn
  refine ⟨D, hDdom, hPD, ?_⟩
  rw [sum_sub_distrib]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  linarith

theorem allocation_loss_identity {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) :
    (∑ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v)) =
      constant Δ k * Fintype.card V - K.Q.card + allocationMean K k := by
  classical
  have hn : (Fintype.card V : ℝ) = ∑ v ∈ K.C, ((K.part v).card + (1 : ℝ)) := by
    exact_mod_cast K.vertex_count
  have hQ : (K.Q.card : ℝ) = ∑ v ∈ K.C, ((K.part v).card : ℝ) := by
    exact_mod_cast K.sum_parts.symm
  rw [hn, hQ, mul_sum]
  unfold localLoss allocationMean
  rw [sum_add_distrib, sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro v hv
  ring

theorem equality_gamma_beta {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hΔ : MaxDegreeLE G Δ) (heq : deficit G Δ k = 0) :
    (gammaK G k : ℝ) = (K.Q.card : ℝ) - allocationBeta K k := by
  classical
  have hh := equality_budget_rigidity K Δ k hΔ heq
  have hsum : (∑ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v)) = 0 :=
    sum_eq_zero hh.2
  rw [allocation_loss_identity] at hsum
  unfold selectionGap at hh
  unfold deficit at heq
  linarith [hh.1]

/-- In the strictly-above-half equality case no external edge survives.
This closes the extra-edge exclusion in paper A2.5.1. -/
theorem equality_external_independent {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ) (heq : deficit G Δ k = 0) :
    ∀ x ∈ K.Q, ∀ y ∈ K.Q, ¬ G.Adj x y := by
  classical
  have hedge := equality_core_edge_rigidity K Δ k hlarge hΔ heq
  have ht : TwinEdges G K.C := fun u hu v hv hadj => (hedge u hu v hv hadj).1
  have hb := equality_core_blocks K Δ k hlarge hΔ heq
  intro x hx y hy hxy
  have hxcover : x ∈ K.C.biUnion K.part := by rw [K.cover]; exact hx
  have hycover : y ∈ K.C.biUnion K.part := by rw [K.cover]; exact hy
  obtain ⟨u, hu, hxu⟩ := mem_biUnion.mp hxcover
  obtain ⟨v, hv, hyv⟩ := mem_biUnion.mp hycover
  let E : Finset V := {u, v}
  have hE : E.card ≤ 2 := by dsimp [E]; exact card_insert_le _ _ |>.trans (by simp)
  have hw : ∀ a ∈ K.C, 0 ≤ (K.part a).card - (1 : ℝ) := by
    intro a ha
    have hc : (1 : ℝ) ≤ (K.part a).card := by exact_mod_cast card_pos.mpr (K.part_nonempty a ha)
    linarith
  have hconst : ∀ S ∈ coreBlocks G K.C, ∀ a ∈ S, ∀ b ∈ S,
      (K.part a).card - (1 : ℝ) = (K.part b).card - (1 : ℝ) := by
    intro S hS a ha b hb'
    obtain ⟨c, hc, rfl⟩ := (mem_coreBlocks G K.C S).mp hS
    rw [(hb c hc).2.1 a ha, (hb c hc).2.1 b hb']
  have hsize : ∀ S ∈ coreBlocks G K.C, k + 1 + E.card ≤ S.card := by
    intro S hS
    obtain ⟨c, hc, rfl⟩ := (mem_coreBlocks G K.C S).mp hS
    have hm := (hb c hc).2.2.2
    omega
  obtain ⟨A, hAC, hAE, hA, hdom, hweight⟩ :=
    block_selection_avoiding G K.C k _ ht hw hconst E hsize
  have hun : u ∉ A := by
    intro huA
    exact disjoint_left.mp hAE huA (by simp [E])
  have hvn : v ∉ A := by
    intro hvA
    exact disjoint_left.mp hAE hvA (by simp [E])
  have hxA : ∀ a ∈ A, ¬ G.Adj a x := by
    intro a ha hadj
    have he := equality_unique_core_neighbor K Δ k hlarge hΔ heq hu hxu (hAC ha) hadj
    exact hun (he ▸ ha)
  have hyA : ∀ a ∈ A, ¬ G.Adj a y := by
    intro a ha hadj
    have he := equality_unique_core_neighbor K Δ k hlarge hΔ heq hv hyv (hAC ha) hadj
    exact hvn (he ▸ ha)
  obtain ⟨D, hD, hdeg, hcard⟩ := complete_property_strict_edge K (DegenerateOn G k)
    (degenerate_closed G k) A hAC hA hdom hx hy hxy hxA hyA
  change (∑ a ∈ A, ((K.part a).card - (1 : ℝ))) = allocationBeta K k at hweight
  rw [hweight] at hcard
  have hγ : (gammaK G k : ℝ) ≤ D.card := by
    exact_mod_cast gamma_le G (DegenerateOn G k) (exists_degenerate_dominating G k) hD hdeg
  have he := equality_gamma_beta K Δ k hΔ heq
  linarith

end DirectionA
