import DirectionA.CriticalCoreSamples

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem criticalSampleBlocks_good {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (B : criticalSampleBlocks K k) : B.val ⊆ criticalGoodCores K k := by
  obtain ⟨c,hc,he⟩ := (mem_criticalSampleBlocks K k B.val).mp B.property
  rw [← he]
  exact clean_closed_good G K.C _ hc

theorem critical_uncovered_iff_owner_absent {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hK : IsLeastEdgeMinimumCore G K.C) {c q : V} (hc : c ∈ criticalGoodCores K k)
    (hq : q ∈ K.part c) {A : Finset V} (hAC : A ⊆ K.C) :
    (∀ a ∈ A, ¬ G.Adj a q) ↔ c ∉ A := by
  have hcC := (mem_filter.mp hc).1
  constructor
  · intro h ha
    exact h c ha (K.part_adj c hcC q hq)
  · intro hn a ha hadj
    have hp : q ∈ externalPrivateNeighbors G K.C c := (critical_good_private K k hK hc).symm ▸ hq
    have he := ((mem_externalPrivateNeighbors G K.C c q).mp hp).2.2 a (hAC ha) hadj
    exact hn (he ▸ ha)

theorem critical_sample_edge_uncovered_iff {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hK : IsLeastEdgeMinimumCore G K.C) (ω : CriticalCoreSamples K k)
    (B D : criticalSampleBlocks K k) {c d q r : V}
    (hcB : c ∈ B.val) (hdD : d ∈ D.val) (hq : q ∈ K.part c) (hr : r ∈ K.part d) :
    EdgeUncovered G (criticalSampledSelection K k ω) (q,r) ↔
      c ∉ (ω B).val ∧ d ∉ (ω D).val := by
  have hAC := (criticalSampledSelection_optimal K k ω).1
  have hqiff := critical_uncovered_iff_owner_absent K k hK (criticalSampleBlocks_good K k B hcB) hq hAC
  have hriff := critical_uncovered_iff_owner_absent K k hK (criticalSampleBlocks_good K k D hdD) hr hAC
  have he : EdgeUncovered G (criticalSampledSelection K k ω) (q,r) ↔
      c ∉ criticalSampledSelection K k ω ∧ d ∉ criticalSampledSelection K k ω := by
    rw [← hqiff,← hriff]
    exact ⟨fun h => ⟨fun a ha => (h a ha).1,fun a ha => (h a ha).2⟩,
      fun h a ha => ⟨h.1 a ha,h.2 a ha⟩⟩
  rw [he,criticalSampledSelection_mem_iff K k ω B hcB,criticalSampledSelection_mem_iff K k ω D hdD]

noncomputable def criticalCleanOutside {G : SimpleGraph V} (K : Allocation G) (k : ℕ) : Finset V :=
  K.Q.filter fun q => ∃ c : K.C, CleanCoreAt G K.C (criticalGoodCores K k) c ∧ q ∈ K.part c.val

theorem critical_clean_outside_owner {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    {q : V} (hq : q ∈ criticalCleanOutside K k) :
    q ∈ K.Q ∧ ∃ c : K.C, CleanCoreAt G K.C (criticalGoodCores K k) c ∧ q ∈ K.part c.val :=
  mem_filter.mp hq

theorem critical_clean_outside_preserved {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    {q : V} (hq : q ∈ criticalCleanOutside K k) : q ∉ criticalPurificationDeletion K k := by
  obtain ⟨_,c,hc,hqc⟩ := critical_clean_outside_owner K k hq
  exact fun hh => disjoint_left.mp (critical_clean_block_retained K k c hc)
    (mem_union_right _ (mem_biUnion.mpr ⟨c.val,mem_insert_self _ _,hqc⟩)) hh

end DirectionA
