import DirectionA.GraphDeletionTransfer

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem critical_sample_block_clique {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    {c : K.C} (hc : CleanCoreAt G K.C (criticalGoodCores K k) c) :
    ∀ x ∈ closedWithin G K.C c.val, ∀ y ∈ closedWithin G K.C c.val, x ≠ y → G.Adj x y := by
  intro x hx y hy hxy
  let a : K.C := ⟨x,closedWithin_subset c.property hx⟩
  let b : K.C := ⟨y,closedWithin_subset c.property hy⟩
  exact hc.2 a b ((clean_reachable_iff_closed G K.C _ hc a).mpr hx)
    ((clean_reachable_iff_closed G K.C _ hc b).mpr hy) (fun he => hxy (congrArg Subtype.val he))

noncomputable def criticalSampleBlocks {G : SimpleGraph V} (K : Allocation G) (k : ℕ) : Finset (Finset V) :=
  K.C.powerset.filter fun B => ∃ c : K.C,
    CleanCoreAt G K.C (criticalGoodCores K k) c ∧ closedWithin G K.C c.val = B

theorem mem_criticalSampleBlocks {G : SimpleGraph V} (K : Allocation G) (k : ℕ) (B : Finset V) :
    B ∈ criticalSampleBlocks K k ↔ ∃ c : K.C,
      CleanCoreAt G K.C (criticalGoodCores K k) c ∧ closedWithin G K.C c.val = B := by
  constructor
  · intro h; exact (mem_filter.mp h).2
  · rintro ⟨c,hc,he⟩
    exact mem_filter.mpr ⟨mem_powerset.mpr (by rw [← he]; exact closedWithin_subset c.property),c,hc,he⟩

theorem criticalSampleBlocks_pairwise {G : SimpleGraph V} (K : Allocation G) (k : ℕ) :
    PairwiseBlocks (criticalSampleBlocks K k) id := by
  intro B hB D hD hne
  obtain ⟨c,hc,he⟩ := (mem_criticalSampleBlocks K k B).mp hB
  obtain ⟨d,hd,hf⟩ := (mem_criticalSampleBlocks K k D).mp hD
  apply disjoint_left.mpr
  intro x hxB hxD
  apply hne
  rw [← he,← hf]
  exact (clean_closed_member_same G K.C _ hc (he.symm ▸ hxB)).symm.trans
    (clean_closed_member_same G K.C _ hd (hf.symm ▸ hxD))

theorem criticalSampleBlocks_card {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (B : criticalSampleBlocks K k) : B.val.card = 2*k+2 := by
  obtain ⟨c,hc,he⟩ := (mem_criticalSampleBlocks K k B.val).mp B.property
  rw [← he]
  exact (critical_clean_core_component_iso K k c hc).1

def CriticalCoreSamples {G : SimpleGraph V} (K : Allocation G) (k : ℕ) : Type _ :=
  (B : criticalSampleBlocks K k) → {T : Finset V // T ∈ B.val.powersetCard (k+1)}

noncomputable instance criticalCoreSamples_fintype {G : SimpleGraph V} (K : Allocation G) (k : ℕ) :
    Fintype (CriticalCoreSamples K k) := by
  unfold CriticalCoreSamples
  infer_instance

theorem criticalCoreSamples_nonempty {G : SimpleGraph V} (K : Allocation G) (k : ℕ) :
    Nonempty (CriticalCoreSamples K k) := by
  have he : ∀ B : criticalSampleBlocks K k, ∃ T : Finset V, T ∈ B.val.powersetCard (k+1) := by
    intro B
    apply powersetCard_nonempty.mpr
    rw [criticalSampleBlocks_card]
    omega
  exact ⟨fun B => ⟨Classical.choose (he B),Classical.choose_spec (he B)⟩⟩

theorem realize_criticalCoreSample {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (ω : CriticalCoreSamples K k) : ∃ A : Finset V, CoreOptimum K k A ∧
      ∀ B : criticalSampleBlocks K k, A ∩ B.val = (ω B).val := by
  let I := criticalSampleBlocks K k
  let T : Finset V → Finset V := fun B => if h : B ∈ I then (ω ⟨B,h⟩).val else ∅
  have ht : ∀ B ∈ I, T B ⊆ B ∧ (T B).card = k+1 := by
    intro B hb
    simpa only [T,dite_eq_left hb] using mem_powersetCard.mp (ω ⟨B,hb⟩).property
  obtain ⟨A,hA,hpres⟩ := exists_prescribed_coreOptimum K k I id T (by
    intro B hb
    obtain ⟨c,hc,he⟩ := (mem_criticalSampleBlocks K k B).mp hb
    rw [← he]
    exact closedWithin_subset c.property) (by
    intro B hb
    obtain ⟨c,hc,he⟩ := (mem_criticalSampleBlocks K k B).mp hb
    rw [← he]
    exact critical_sample_block_clique K k hc) (by
    intro B hb x hx y hy hyn hxy
    obtain ⟨c,hc,he⟩ := (mem_criticalSampleBlocks K k B).mp hb
    have hxc : x ∈ closedWithin G K.C c.val := he.symm ▸ hx
    have hyx : y ∈ closedWithin G K.C x := mem_insert_of_mem (mem_filter.mpr ⟨hy,hxy⟩)
    rw [clean_closed_member_same G K.C _ hc hxc,he] at hyx
    exact hyn hyx) (by
    intro B hb x hx y hy
    obtain ⟨c,hc,he⟩ := (mem_criticalSampleBlocks K k B).mp hb
    have hxg := clean_closed_good G K.C _ hc (he.symm ▸ hx)
    have hyg := clean_closed_good G K.C _ hc (he.symm ▸ hy)
    rw [(mem_filter.mp hxg).2.1,(mem_filter.mp hyg).2.1])
    (criticalSampleBlocks_pairwise K k) ht
  refine ⟨A,hA,?_⟩
  intro B
  have hb : B.val ∈ I := B.property
  simpa only [id_eq,T,dite_eq_left hb] using hpres B.val B.property

noncomputable def criticalSampledSelection {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (ω : CriticalCoreSamples K k) : Finset V := Classical.choose (realize_criticalCoreSample K k ω)

theorem criticalSampledSelection_optimal {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (ω : CriticalCoreSamples K k) : CoreOptimum K k (criticalSampledSelection K k ω) :=
  (Classical.choose_spec (realize_criticalCoreSample K k ω)).1

theorem criticalSampledSelection_inter {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (ω : CriticalCoreSamples K k) (B : criticalSampleBlocks K k) :
    criticalSampledSelection K k ω ∩ B.val = (ω B).val :=
  (Classical.choose_spec (realize_criticalCoreSample K k ω)).2 B

theorem criticalSampledSelection_mem_iff {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (ω : CriticalCoreSamples K k) (B : criticalSampleBlocks K k) {x : V} (hx : x ∈ B.val) :
    x ∈ criticalSampledSelection K k ω ↔ x ∈ (ω B).val := by
  have he := criticalSampledSelection_inter K k ω B
  exact ⟨fun ha => he ▸ mem_inter.mpr ⟨ha,hx⟩,fun ht => (mem_inter.mp (he.symm ▸ ht)).1⟩

end DirectionA
