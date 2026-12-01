import DirectionA.ConcreteCoreSamples

namespace DirectionA
open Finset ForestBipartite DominationTransfer
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A retained external vertex is uncovered precisely when its unique original
core owner is absent from the selected core. -/
theorem retained_uncovered_iff_owner_absent {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hΔ : MaxDegreeLE G Δ) {c : K.C} {q : V} (hq : q ∈ K.part c.val)
    (hkeep : q ∉ preMatchingDeletion K Δ k) {A : Finset V} (hAC : A ⊆ K.C) :
    (∀ a ∈ A, ¬ G.Adj a q) ↔ c.val ∉ A := by
  constructor
  · intro h hc
    exact h c.val hc (K.part_adj c.val c.property q hq)
  · intro h a ha hadj
    have he := preMatching_unique_core_neighbor K Δ k hΔ hq hkeep (hAC ha) hadj
    exact h (he ▸ ha)

theorem retained_edge_uncovered_iff_owners_absent {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hΔ : MaxDegreeLE G Δ) {c d : K.C} {q r : V}
    (hq : q ∈ K.part c.val) (hr : r ∈ K.part d.val)
    (hqkeep : q ∉ preMatchingDeletion K Δ k) (hrkeep : r ∉ preMatchingDeletion K Δ k)
    {A : Finset V} (hAC : A ⊆ K.C) :
    EdgeUncovered G A (q, r) ↔ c.val ∉ A ∧ d.val ∉ A := by
  rw [← retained_uncovered_iff_owner_absent K Δ k hΔ hq hqkeep hAC,
    ← retained_uncovered_iff_owner_absent K Δ k hΔ hr hrkeep hAC]
  exact ⟨fun h => ⟨fun a ha => (h a ha).1, fun a ha => (h a ha).2⟩,
    fun h a ha => ⟨h.1 a ha, h.2 a ha⟩⟩

theorem sampledCoreSelection_mem_iff {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (ω : CleanBlockSamples K Δ k) (B : cleanCoreBlocks K Δ k) {x : V} (hx : x ∈ B.val) :
    x ∈ sampledCoreSelection K Δ k ω ↔ x ∈ (ω B).val := by
  have he := sampledCoreSelection_inter K Δ k ω B
  constructor
  · intro ha; exact he ▸ mem_inter.mpr ⟨ha, hx⟩
  · intro ht; exact (mem_inter.mp (he.symm ▸ ht)).1

/-- An equality of actual events for the constructed original-graph family. -/
theorem sampled_edge_uncovered_iff {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hΔ : MaxDegreeLE G Δ) (ω : CleanBlockSamples K Δ k)
    (B D : cleanCoreBlocks K Δ k) {c d : K.C} {q r : V}
    (hcB : c.val ∈ B.val) (hdD : d.val ∈ D.val)
    (hq : q ∈ K.part c.val) (hr : r ∈ K.part d.val)
    (hqkeep : q ∉ preMatchingDeletion K Δ k) (hrkeep : r ∉ preMatchingDeletion K Δ k) :
    EdgeUncovered G (sampledCoreSelection K Δ k ω) (q, r) ↔
      c.val ∉ (ω B).val ∧ d.val ∉ (ω D).val := by
  rw [retained_edge_uncovered_iff_owners_absent K Δ k hΔ hq hr hqkeep hrkeep
    (sampledCoreSelection_optimal K Δ k ω).1,
    sampledCoreSelection_mem_iff K Δ k ω B hcB,
    sampledCoreSelection_mem_iff K Δ k ω D hdD]

end DirectionA
