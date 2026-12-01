import DirectionA.CriticalUncoveredEvents

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def criticalMatchingProbability (k : ℕ) : ℝ := (k:ℝ)/(2*(2*(k:ℝ)+1))

theorem criticalMatchingProbability_pos (k : ℕ) (hk : 1 ≤ k) : 0 < criticalMatchingProbability k := by
  unfold criticalMatchingProbability
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  positivity

theorem criticalMatchingProbability_le_quarter (k : ℕ) : criticalMatchingProbability k ≤ 1/4 := by
  unfold criticalMatchingProbability
  apply (div_le_iff₀ (by positivity : 0 < 2*(2*(k:ℝ)+1))).mpr
  linarith

theorem critical_pairAvoidRatio (k : ℕ) : pairAvoidRatio (2*k+2) (k+1) = criticalMatchingProbability k := by
  unfold pairAvoidRatio criticalMatchingProbability
  push_cast
  have hd : 0 < (2*(k:ℝ)+2)*((2*(k:ℝ)+2)-1) :=
    mul_pos (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  apply (div_eq_div_iff hd.ne' (by positivity : 2*(2*(k:ℝ)+1) ≠ 0)).mpr
  ring

theorem critical_block_one_avoid {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (B : criticalSampleBlocks K k) {x : V} (hx : x ∈ B.val) :
    uniformAvoidProbability B.val {x} (k+1) = 1/2 := by
  rw [uniformAvoidProbability_one _ hx _ (by rw [criticalSampleBlocks_card]; omega)]
  rw [criticalSampleBlocks_card]
  push_cast
  apply (div_eq_div_iff (by positivity : 2*(k:ℝ)+2 ≠ 0) (by norm_num : (2:ℝ) ≠ 0)).mpr
  ring

theorem critical_block_two_avoid {G : SimpleGraph V} (K : Allocation G) (k : ℕ) (hk : 1 ≤ k)
    (B : criticalSampleBlocks K k) {x y : V} (hx : x ∈ B.val) (hy : y ∈ B.val) (hxy : x ≠ y) :
    uniformAvoidProbability B.val {x,y} (k+1) = criticalMatchingProbability k := by
  rw [uniformAvoidProbability_two _ hx hy hxy _ (by rw [criticalSampleBlocks_card]; omega)]
  change pairAvoidRatio B.val.card (k+1) = _
  rw [criticalSampleBlocks_card,critical_pairAvoidRatio]

theorem critical_sample_same_block_frequency {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hK : IsLeastEdgeMinimumCore G K.C) (B : criticalSampleBlocks K k) {c d q r : V}
    (hcB : c ∈ B.val) (hdB : d ∈ B.val) (hq : q ∈ K.part c) (hr : r ∈ K.part d) :
    uncoveredFrequency G (criticalSampledSelection K k) (q,r) =
      uniformAvoidProbability B.val {c,d} (k+1) := by
  letI : Nonempty (CriticalCoreSamples K k) := criticalCoreSamples_nonempty K k
  let β := fun D : criticalSampleBlocks K k => {T : Finset V // T ∈ D.val.powersetCard (k+1)}
  letI : ∀ D, Nonempty (β D) := fun D => ⟨(Classical.choice (inferInstance : Nonempty (CriticalCoreSamples K k))) D⟩
  rw [uncoveredFrequency_eq_event]
  calc
    _ = finiteEventFrequency (fun ω : CriticalCoreSamples K k => Disjoint (ω B).val {c,d}) := by
      apply finiteEventFrequency_congr
      intro ω
      rw [critical_sample_edge_uncovered_iff K k hK ω B B hcB hdB hq hr]
      simp
    _ = finiteEventFrequency (fun T : B.val.powersetCard (k+1) => Disjoint T.val {c,d}) :=
      finiteEventFrequency_coordinate β B (fun T => Disjoint T.val {c,d})
    _ = _ := finiteEventFrequency_subset_avoid _ _ _

theorem critical_sample_distinct_blocks_frequency {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hK : IsLeastEdgeMinimumCore G K.C) (B D : criticalSampleBlocks K k) (hDB : D ≠ B) {c d q r : V}
    (hcB : c ∈ B.val) (hdD : d ∈ D.val) (hq : q ∈ K.part c) (hr : r ∈ K.part d) :
    uncoveredFrequency G (criticalSampledSelection K k) (q,r) =
      independentAvoidProbability B.val {c} D.val {d} (k+1) (k+1) := by
  letI : Nonempty (CriticalCoreSamples K k) := criticalCoreSamples_nonempty K k
  let β := fun E : criticalSampleBlocks K k => {T : Finset V // T ∈ E.val.powersetCard (k+1)}
  letI : ∀ E, Nonempty (β E) := fun E => ⟨(Classical.choice (inferInstance : Nonempty (CriticalCoreSamples K k))) E⟩
  rw [uncoveredFrequency_eq_event,independentAvoidProbability_product]
  calc
    _ = finiteEventFrequency (fun ω : CriticalCoreSamples K k =>
        Disjoint (ω B).val {c} ∧ Disjoint (ω D).val {d}) := by
      apply finiteEventFrequency_congr
      intro ω
      rw [critical_sample_edge_uncovered_iff K k hK ω B D hcB hdD hq hr]
      simp
    _ = finiteEventFrequency (fun T : B.val.powersetCard (k+1) => Disjoint T.val {c}) *
        finiteEventFrequency (fun T : D.val.powersetCard (k+1) => Disjoint T.val {d}) :=
      finiteEventFrequency_two_coordinates β B D hDB (fun T => Disjoint T.val {c})
        (fun T => Disjoint T.val {d})
    _ = _ := by rw [finiteEventFrequency_subset_avoid,finiteEventFrequency_subset_avoid]

theorem critical_sample_uncovered_frequency_lower {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hk : 1 ≤ k) (hK : IsLeastEdgeMinimumCore G K.C) {q r : V}
    (hq : q ∈ criticalCleanOutside K k) (hr : r ∈ criticalCleanOutside K k) :
    criticalMatchingProbability k ≤ uncoveredFrequency G (criticalSampledSelection K k) (q,r) := by
  obtain ⟨_,c,hc,hqc⟩ := critical_clean_outside_owner K k hq
  obtain ⟨_,d,hd,hrd⟩ := critical_clean_outside_owner K k hr
  let B : criticalSampleBlocks K k := ⟨closedWithin G K.C c.val,(mem_criticalSampleBlocks K k _).mpr ⟨c,hc,rfl⟩⟩
  let D : criticalSampleBlocks K k := ⟨closedWithin G K.C d.val,(mem_criticalSampleBlocks K k _).mpr ⟨d,hd,rfl⟩⟩
  have hcB : c.val ∈ B.val := mem_insert_self _ _
  have hdD : d.val ∈ D.val := mem_insert_self _ _
  by_cases he : D = B
  · have hdB : d.val ∈ B.val := he ▸ hdD
    rw [critical_sample_same_block_frequency K k hK B hcB hdB hqc hrd]
    by_cases hcd : c.val = d.val
    · simp only [← hcd,insert_eq_of_mem (mem_singleton_self _)]
      rw [critical_block_one_avoid K k B hcB]
      exact (criticalMatchingProbability_le_quarter k).trans (by norm_num)
    · rw [critical_block_two_avoid K k hk B hcB hdB hcd]
  · rw [critical_sample_distinct_blocks_frequency K k hK B D he hcB hdD hqc hrd,
      independentAvoidProbability_product,critical_block_one_avoid K k B hcB,critical_block_one_avoid K k D hdD]
    norm_num
    exact criticalMatchingProbability_le_quarter k

/-- Original-graph common budget for any matching of surviving clean-positive
external vertices. No additional remaining-graph deficit factor is needed. -/
theorem critical_matching_common_budget {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hk : 1 ≤ k) (hK : IsLeastEdgeMinimumCore G K.C) (M : Finset (V × V))
    (hM : DisjointEdgeEndpoints M) (he : ∀ e ∈ M, G.Adj e.1 e.2)
    (hQ : ∀ e ∈ M, e.1 ∈ criticalCleanOutside K k ∧ e.2 ∈ criticalCleanOutside K k) :
    (∑ c ∈ K.C, localLoss (2*k+3) k (K.part c).card (degreeIn G K.C c)) + selectionGap K k +
      criticalMatchingProbability k*M.card ≤ halfDeficit G k := by
  letI : Nonempty (CriticalCoreSamples K k) := criticalCoreSamples_nonempty K k
  have hb := averaged_matching_deficit_budget K (2*k+3) k (criticalSampledSelection K k)
    (fun ω => (criticalSampledSelection_optimal K k ω).1)
    (fun ω => (criticalSampledSelection_optimal K k ω).2.1)
    (fun ω => (criticalSampledSelection_optimal K k ω).2.2.1)
    (fun ω => (criticalSampledSelection_optimal K k ω).2.2.2) M hM he
    (fun e hem => ⟨(critical_clean_outside_owner K k (hQ e hem).1).1,
      (critical_clean_outside_owner K k (hQ e hem).2).1⟩)
    (criticalMatchingProbability k)
    (fun e hem => critical_sample_uncovered_frequency_lower K k hk hK (hQ e hem).1 (hQ e hem).2)
  simpa only [deficit_eq_half (2*k+3) k (by omega)] using hb

end DirectionA
