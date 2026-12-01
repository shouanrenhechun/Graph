import DirectionA.FiniteProductFrequency

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sampled_same_block_frequency {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ)
    (B : cleanCoreBlocks K Δ k) {c d : K.C} {q r : V}
    (hcB : c.val ∈ B.val) (hdB : d.val ∈ B.val)
    (hq : q ∈ K.part c.val) (hr : r ∈ K.part d.val)
    (hqkeep : q ∉ preMatchingDeletion K Δ k) (hrkeep : r ∉ preMatchingDeletion K Δ k) :
    uncoveredFrequency G (sampledCoreSelection K Δ k) (q, r) =
      uniformAvoidProbability B.val {c.val, d.val} (k + 1) := by
  classical
  letI : Nonempty (CleanBlockSamples K Δ k) := cleanBlockSamples_nonempty K Δ k hlarge
  let β := fun D : cleanCoreBlocks K Δ k => {T : Finset V // T ∈ D.val.powersetCard (k + 1)}
  letI : ∀ D, Nonempty (β D) := fun D => ⟨(Classical.choice (inferInstance : Nonempty (CleanBlockSamples K Δ k))) D⟩
  rw [uncoveredFrequency_eq_event]
  calc
    _ = finiteEventFrequency (fun ω : CleanBlockSamples K Δ k => Disjoint (ω B).val {c.val, d.val}) := by
      apply finiteEventFrequency_congr
      intro ω
      rw [sampled_edge_uncovered_iff K Δ k hΔ ω B B hcB hdB hq hr hqkeep hrkeep]
      simp
    _ = finiteEventFrequency (fun T : B.val.powersetCard (k + 1) => Disjoint T.val {c.val, d.val}) :=
      finiteEventFrequency_coordinate β B (fun T => Disjoint T.val {c.val, d.val})
    _ = _ := finiteEventFrequency_subset_avoid _ _ _

theorem sampled_distinct_blocks_frequency {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ)
    (B D : cleanCoreBlocks K Δ k) (hDB : D ≠ B) {c d : K.C} {q r : V}
    (hcB : c.val ∈ B.val) (hdD : d.val ∈ D.val)
    (hq : q ∈ K.part c.val) (hr : r ∈ K.part d.val)
    (hqkeep : q ∉ preMatchingDeletion K Δ k) (hrkeep : r ∉ preMatchingDeletion K Δ k) :
    uncoveredFrequency G (sampledCoreSelection K Δ k) (q, r) =
      independentAvoidProbability B.val {c.val} D.val {d.val} (k + 1) (k + 1) := by
  classical
  letI : Nonempty (CleanBlockSamples K Δ k) := cleanBlockSamples_nonempty K Δ k hlarge
  let β := fun E : cleanCoreBlocks K Δ k => {T : Finset V // T ∈ E.val.powersetCard (k + 1)}
  letI : ∀ E, Nonempty (β E) := fun E => ⟨(Classical.choice (inferInstance : Nonempty (CleanBlockSamples K Δ k))) E⟩
  rw [uncoveredFrequency_eq_event, independentAvoidProbability_product]
  calc
    _ = finiteEventFrequency (fun ω : CleanBlockSamples K Δ k =>
        Disjoint (ω B).val {c.val} ∧ Disjoint (ω D).val {d.val}) := by
      apply finiteEventFrequency_congr
      intro ω
      rw [sampled_edge_uncovered_iff K Δ k hΔ ω B D hcB hdD hq hr hqkeep hrkeep]
      simp
    _ = finiteEventFrequency (fun T : B.val.powersetCard (k + 1) => Disjoint T.val {c.val}) *
        finiteEventFrequency (fun T : D.val.powersetCard (k + 1) => Disjoint T.val {d.val}) :=
      finiteEventFrequency_two_coordinates β B D hDB (fun T => Disjoint T.val {c.val})
        (fun T => Disjoint T.val {d.val})
    _ = _ := by rw [finiteEventFrequency_subset_avoid, finiteEventFrequency_subset_avoid]

/-- The frequency bound now applies to every actual retained external pair in
the constructed beta-optimal family, with no frequency hypothesis. -/
theorem sampled_uncoveredFrequency_lower {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ) {q r : V}
    (hqQ : q ∈ K.Q) (hrQ : r ∈ K.Q)
    (hqkeep : q ∉ preMatchingDeletion K Δ k) (hrkeep : r ∉ preMatchingDeletion K Δ k) :
    minimumAvoidProbability Δ k hlarge ≤ uncoveredFrequency G (sampledCoreSelection K Δ k) (q, r) := by
  classical
  obtain ⟨c, hc, hq, _⟩ := preMatching_remaining_fullBlock K Δ k hqQ hqkeep
  obtain ⟨d, hd, hr, _⟩ := preMatching_remaining_fullBlock K Δ k hrQ hrkeep
  let B : cleanCoreBlocks K Δ k := ⟨closedWithin G K.C c.val,
    (mem_cleanCoreBlocks K Δ k _).mpr ⟨c, hc, rfl⟩⟩
  let D : cleanCoreBlocks K Δ k := ⟨closedWithin G K.C d.val,
    (mem_cleanCoreBlocks K Δ k _).mpr ⟨d, hd, rfl⟩⟩
  have hcB : c.val ∈ B.val := mem_insert_self _ _
  have hdD : d.val ∈ D.val := mem_insert_self _ _
  by_cases he : D = B
  · have hdB : d.val ∈ B.val := he ▸ hdD
    rw [sampled_same_block_frequency K Δ k hlarge hΔ B hcB hdB hq hr hqkeep hrkeep]
    by_cases hcd : c.val = d.val
    · simp only [← hcd, insert_eq_of_mem (mem_singleton_self _)]
      exact clean_block_one_avoid_lower K Δ k hlarge hc hcB
    · exact clean_block_two_avoid_lower K Δ k hlarge hc hcB hdB hcd
  · rw [sampled_distinct_blocks_frequency K Δ k hlarge hΔ B D he hcB hdD hq hr hqkeep hrkeep]
    exact clean_blocks_independent_avoid_lower K Δ k hlarge hc hd hcB hdD

/-- Actual p*|M| public budget for any matching retained after the deterministic
pre-matching deletion. All sampling, optimality and frequency facts are proved. -/
theorem sampled_matching_deficit_budget {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ)
    (M : Finset (V × V)) (hM : DisjointEdgeEndpoints M)
    (he : ∀ e ∈ M, G.Adj e.1 e.2)
    (hQ : ∀ e ∈ M, e.1 ∈ K.Q ∧ e.2 ∈ K.Q)
    (hkeep : ∀ e ∈ M, e.1 ∉ preMatchingDeletion K Δ k ∧ e.2 ∉ preMatchingDeletion K Δ k) :
    (∑ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v)) + selectionGap K k +
      minimumAvoidProbability Δ k hlarge * M.card ≤ deficit G Δ k := by
  classical
  letI : Nonempty (CleanBlockSamples K Δ k) := cleanBlockSamples_nonempty K Δ k hlarge
  apply averaged_matching_deficit_budget K Δ k (sampledCoreSelection K Δ k)
    (fun ω => (sampledCoreSelection_optimal K Δ k ω).1)
    (fun ω => (sampledCoreSelection_optimal K Δ k ω).2.1)
    (fun ω => (sampledCoreSelection_optimal K Δ k ω).2.2.1)
    (fun ω => (sampledCoreSelection_optimal K Δ k ω).2.2.2) M hM he hQ
  intro e hem
  exact sampled_uncoveredFrequency_lower K Δ k hlarge hΔ (hQ e hem).1 (hQ e hem).2
    (hkeep e hem).1 (hkeep e hem).2

end DirectionA
