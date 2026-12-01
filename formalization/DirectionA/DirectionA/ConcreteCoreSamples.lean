import DirectionA.PrescribedCoreChoices

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def cleanCoreBlocks {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) : Finset (Finset V) := by
  classical exact K.C.powerset.filter fun B => ∃ c : K.C,
    CleanCoreAt G K.C (goodCores K Δ k) c ∧ closedWithin G K.C c.val = B

theorem mem_cleanCoreBlocks {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) (B : Finset V) :
    B ∈ cleanCoreBlocks K Δ k ↔ ∃ c : K.C,
      CleanCoreAt G K.C (goodCores K Δ k) c ∧ closedWithin G K.C c.val = B := by
  classical
  constructor
  · intro hb; exact (mem_filter.mp hb).2
  · rintro ⟨c, hc, he⟩
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr ?_, c, hc, he⟩
    rw [← he]
    exact closedWithin_subset c.property

theorem cleanCoreBlocks_pairwise {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) :
    PairwiseBlocks (cleanCoreBlocks K Δ k) id := by
  classical
  intro B hB D hD hne
  obtain ⟨c, hc, he⟩ := (mem_cleanCoreBlocks K Δ k B).mp hB
  obtain ⟨d, hd, hf⟩ := (mem_cleanCoreBlocks K Δ k D).mp hD
  apply disjoint_left.mpr
  intro x hxB hxD
  have hxc : x ∈ closedWithin G K.C c.val := he.symm ▸ hxB
  have hxd : x ∈ closedWithin G K.C d.val := hf.symm ▸ hxD
  apply hne
  rw [← he, ← hf]
  exact (clean_closed_member_same G K.C _ hc hxc).symm.trans (clean_closed_member_same G K.C _ hd hxd)

def CleanBlockSamples {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) : Type _ :=
  (B : cleanCoreBlocks K Δ k) → {T : Finset V // T ∈ B.val.powersetCard (k + 1)}

noncomputable instance cleanBlockSamples_fintype {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) :
    Fintype (CleanBlockSamples K Δ k) := by
  classical unfold CleanBlockSamples; infer_instance

theorem cleanBlockSamples_nonempty {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) : Nonempty (CleanBlockSamples K Δ k) := by
  classical
  have hex : ∀ B : cleanCoreBlocks K Δ k, ∃ T : Finset V, T ∈ B.val.powersetCard (k + 1) := by
    intro B
    obtain ⟨c, hc, he⟩ := (mem_cleanCoreBlocks K Δ k B.val).mp B.property
    have hg := hc.1 c (SimpleGraph.Reachable.refl c)
    have hd := (good_core_data K Δ k hlarge hg).1
    apply powersetCard_nonempty.mpr
    rw [← he, card_closedWithin]
    omega
  exact ⟨fun B => ⟨Classical.choose (hex B), Classical.choose_spec (hex B)⟩⟩

theorem realize_cleanBlockSample {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (ω : CleanBlockSamples K Δ k) : ∃ A : Finset V, CoreOptimum K k A ∧
      ∀ B : cleanCoreBlocks K Δ k, A ∩ B.val = (ω B).val := by
  classical
  let I := cleanCoreBlocks K Δ k
  have hBC : ∀ B ∈ I, B ⊆ K.C := by
    intro B hb
    obtain ⟨c, hc, he⟩ := (mem_cleanCoreBlocks K Δ k B).mp hb
    rw [← he]; exact closedWithin_subset c.property
  let T : Finset V → Finset V := fun B => if h : B ∈ I then (ω ⟨B, h⟩).val else ∅
  have ht : ∀ B ∈ I, T B ⊆ B ∧ (T B).card = k + 1 := by
    intro B hb
    have hh := mem_powersetCard.mp (ω ⟨B, hb⟩).property
    simpa only [T, dite_eq_left hb] using hh
  obtain ⟨A, hA, hp⟩ := exists_prescribed_coreOptimum K k I id T hBC (by
    intro B hb
    obtain ⟨c, hc, he⟩ := (mem_cleanCoreBlocks K Δ k B).mp hb
    rw [← he]; exact clean_closed_clique K Δ k hc) (by
    intro B hb x hx y hy hyn hxy
    obtain ⟨c, hc, he⟩ := (mem_cleanCoreBlocks K Δ k B).mp hb
    have hxc : x ∈ closedWithin G K.C c.val := he.symm ▸ hx
    have hyx : y ∈ closedWithin G K.C x := mem_insert_of_mem (mem_filter.mpr ⟨hy, hxy⟩)
    rw [clean_closed_member_same G K.C _ hc hxc, he] at hyx
    exact hyn hyx) (by
    intro B hb x hx y hy
    obtain ⟨c, hc, he⟩ := (mem_cleanCoreBlocks K Δ k B).mp hb
    exact (clean_part_card_same K Δ k hc (he.symm ▸ hx)).trans
      (clean_part_card_same K Δ k hc (he.symm ▸ hy)).symm) (cleanCoreBlocks_pairwise K Δ k) ht
  refine ⟨A, hA, ?_⟩
  intro B
  have hh := hp B.val B.property
  have hb : B.val ∈ I := B.property
  simpa only [id_eq, T, dite_eq_left hb] using hh

noncomputable def sampledCoreSelection {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (ω : CleanBlockSamples K Δ k) : Finset V := Classical.choose (realize_cleanBlockSample K Δ k ω)

theorem sampledCoreSelection_optimal {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (ω : CleanBlockSamples K Δ k) : CoreOptimum K k (sampledCoreSelection K Δ k ω) :=
  (Classical.choose_spec (realize_cleanBlockSample K Δ k ω)).1

theorem sampledCoreSelection_inter {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (ω : CleanBlockSamples K Δ k) (B : cleanCoreBlocks K Δ k) :
    sampledCoreSelection K Δ k ω ∩ B.val = (ω B).val :=
  (Classical.choose_spec (realize_cleanBlockSample K Δ k ω)).2 B

end DirectionA
