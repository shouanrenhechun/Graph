import DirectionA.Parameters

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def gammaK (G : SimpleGraph V) (k : ℕ) : ℕ :=
  gamma G (DegenerateOn G k) (exists_degenerate_dominating G k)

noncomputable def deficit (G : SimpleGraph V) (Δ k : ℕ) : ℝ :=
  constant Δ k * Fintype.card V - gammaK G k

noncomputable def allocationBeta {G : SimpleGraph V} (K : Allocation G) (k : ℕ) : ℝ :=
  beta K.C (DegenerateOn G k) (degenerate_empty G k)
    (fun v => (K.part v).card - (1 : ℝ))

noncomputable def allocationMean {G : SimpleGraph V} (K : Allocation G) (k : ℕ) : ℝ :=
  ∑ v ∈ K.C, ((K.part v).card - (1 : ℝ)) * selectionProbability k (degreeIn G K.C v)

noncomputable def selectionGap {G : SimpleGraph V} (K : Allocation G) (k : ℕ) : ℝ :=
  allocationBeta K k - allocationMean K k

theorem selectionGap_nonneg {G : SimpleGraph V} (K : Allocation G) (k : ℕ) :
    0 ≤ selectionGap K k := by
  classical
  obtain ⟨F, hFC, hF, hweight⟩ := weighted_degenerate G K.C k
    (fun v => (K.part v).card - (1 : ℝ))
  have hmem : F ∈ feasibleSelections K.C (DegenerateOn G k) := by
    simp only [feasibleSelections, mem_filter, mem_powerset]
    exact ⟨hFC, hF⟩
  have hle := Finset.le_sup' (fun F : Finset V => ∑ v ∈ F, ((K.part v).card - (1 : ℝ))) hmem
  change (∑ v ∈ F, ((K.part v).card - (1 : ℝ))) ≤ allocationBeta K k at hle
  unfold selectionGap allocationMean
  linarith

theorem allocation_budget {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) :
    (∑ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v)) + selectionGap K k ≤
      deficit G Δ k := by
  classical
  obtain ⟨D, hD, hdeg, hcard⟩ := transfer_beta K (DegenerateOn G k) (degenerate_closed G k)
  have hγ : (gammaK G k : ℝ) ≤ D.card := by
    exact_mod_cast gamma_le G (DegenerateOn G k) (exists_degenerate_dominating G k) hD hdeg
  have hn : (Fintype.card V : ℝ) = ∑ v ∈ K.C, ((K.part v).card + (1 : ℝ)) := by
    exact_mod_cast K.vertex_count
  have hQ : (K.Q.card : ℝ) = ∑ v ∈ K.C, ((K.part v).card : ℝ) := by
    exact_mod_cast K.sum_parts.symm
  change (D.card : ℝ) ≤ (K.Q.card : ℝ) - allocationBeta K k at hcard
  unfold deficit selectionGap allocationMean localLoss
  rw [hn, hQ] at *
  simp only [sum_add_distrib, sum_sub_distrib]
  have hCsum : (∑ v ∈ K.C, constant Δ k * ((K.part v).card + (1 : ℝ))) =
      constant Δ k * ((∑ v ∈ K.C, ((K.part v).card : ℝ)) + ∑ _v ∈ K.C, (1 : ℝ)) := by
    rw [← mul_sum, sum_add_distrib]
  have hcomm : (∑ v ∈ K.C, selectionProbability k (degreeIn G K.C v) *
      ((K.part v).card - (1 : ℝ))) =
      ∑ v ∈ K.C, ((K.part v).card - (1 : ℝ)) * selectionProbability k (degreeIn G K.C v) := by
    apply sum_congr rfl
    intro v hv
    ring
  rw [hcomm, hCsum]
  linarith

theorem deficit_nonneg {G : SimpleGraph V} (Δ k : ℕ)
    (hno : NoIsolates G) (hΔ : MaxDegreeLE G Δ) : 0 ≤ deficit G Δ k := by
  obtain ⟨D, hD, hdeg, hc⟩ := degenerate_upper_bound G Δ k hno hΔ
  have hg : (gammaK G k : ℝ) ≤ D.card := by
    exact_mod_cast gamma_le G (DegenerateOn G k) (exists_degenerate_dominating G k) hD hdeg
  unfold deficit
  linarith

/-- Actual equality of the domination number forces all local losses and the
actual weighted selection gap to vanish, for every allocation. -/
theorem equality_budget_rigidity {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hΔ : MaxDegreeLE G Δ) (heq : deficit G Δ k = 0) :
    selectionGap K k = 0 ∧
      ∀ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v) = 0 := by
  classical
  have hlocal : ∀ v ∈ K.C, 0 ≤ localLoss Δ k (K.part v).card (degreeIn G K.C v) := by
    intro v hv
    exact localLoss_nonneg Δ k _ _ (card_pos.mpr (K.part_nonempty v hv))
      (K.local_degree_bound Δ hΔ v hv)
  have hsum := sum_nonneg hlocal
  have hgap := selectionGap_nonneg K k
  have hb := allocation_budget K Δ k
  rw [heq] at hb
  have hz : (∑ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v)) = 0 := by linarith
  exact ⟨by linarith, (sum_eq_zero_iff_of_nonneg hlocal).mp hz⟩

theorem equality_optimal_saturated {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ) (heq : deficit G Δ k = 0) :
    ∀ v ∈ K.C, (K.part v).card ∈ optimalParameters Δ k ∧
      degreeIn G K.C v + (K.part v).card = Δ := by
  intro v hv
  exact (localLoss_eq_zero_iff Δ k _ _ hlarge (card_pos.mpr (K.part_nonempty v hv))
    (K.local_degree_bound Δ hΔ v hv)).mp ((equality_budget_rigidity K Δ k hΔ heq).2 v hv)

/-- Saturation forbids every additional edge from a core to another owner's part. -/
theorem saturated_neighbors {G : SimpleGraph V} (K : Allocation G) (Δ : ℕ)
    (hΔ : MaxDegreeLE G Δ) {v : V} (hv : v ∈ K.C)
    (hsat : degreeIn G K.C v + (K.part v).card = Δ) :
    neighbors G univ v = neighbors G K.C v ∪ K.part v := by
  classical
  have hd : Disjoint (neighbors G K.C v) (K.part v) :=
    Disjoint.mono (filter_subset _ _) (K.part_subset v hv) K.disjoint
  have hsub : neighbors G K.C v ∪ K.part v ⊆ neighbors G univ v := by
    intro q hq
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rcases mem_union.mp hq with hq | hq
    · exact (mem_filter.mp hq).2
    · exact K.part_adj v hv q hq
  apply Eq.symm
  apply eq_of_subset_of_card_le hsub
  rw [card_union_of_disjoint hd]
  change degreeIn G univ v ≤ degreeIn G K.C v + (K.part v).card
  rw [hsat]
  exact hΔ v

theorem equality_unique_core_neighbor {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ) (heq : deficit G Δ k = 0)
    {v q u : V} (hv : v ∈ K.C) (hq : q ∈ K.part v) (hu : u ∈ K.C)
    (hadj : G.Adj u q) : u = v := by
  classical
  have hsat := (equality_optimal_saturated K Δ k hlarge hΔ heq u hu).2
  have hmem : q ∈ neighbors G univ u := mem_filter.mpr ⟨mem_univ _, hadj⟩
  rw [saturated_neighbors K Δ hΔ hu hsat] at hmem
  have hqQ := K.part_subset v hv hq
  rcases mem_union.mp hmem with hc | hp
  · exact (Finset.disjoint_left.mp K.disjoint (mem_filter.mp hc).1 hqQ).elim
  · by_contra hne
    exact Finset.disjoint_left.mp (K.part_disjoint u hu v hv hne) hp hq

end DirectionA
