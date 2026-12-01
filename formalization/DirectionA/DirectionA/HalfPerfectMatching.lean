import DirectionA.MatchingForcedSelection

namespace DirectionA
open Finset ForestBipartite DominationTransfer
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A bipartition equivalence along actual graph edges gives a perfect pairing. -/
noncomputable def pairing_of_partition_equiv (G : SimpleGraph V) (C Q : Finset V)
    (hd : Disjoint C Q) (hu : C ∪ Q = univ) (e : C ≃ Q)
    (ha : ∀ c : C, G.Adj c.val (e c).val) : PerfectPairing G := by
  classical
  have hq (v : V) (hv : v ∉ C) : v ∈ Q := by
    have hm : v ∈ C ∪ Q := by rw [hu]; exact mem_univ v
    exact (mem_union.mp hm).resolve_left hv
  let mate : V → V := fun v => if hv : v ∈ C then (e ⟨v, hv⟩).val
    else (e.symm ⟨v, hq v hv⟩).val
  refine ⟨mate, ?_, ?_⟩
  · intro v
    by_cases hv : v ∈ C
    · have hn : (e ⟨v, hv⟩).val ∉ C := fun hc =>
        disjoint_left.mp hd hc (e ⟨v, hv⟩).property
      simp [mate, hv, hn]
    · have hc : (e.symm ⟨v, hq v hv⟩).val ∈ C := (e.symm ⟨v, hq v hv⟩).property
      simp [mate, hv, hc]
  · intro v
    by_cases hv : v ∈ C
    · simpa only [mate, dite_eq_left hv] using ha ⟨v, hv⟩
    · have hh := (ha (e.symm ⟨v, hq v hv⟩)).symm
      simpa only [mate, dite_eq_right hv, e.apply_symm_apply] using hh

theorem allocation_single_parts_pairing {G : SimpleGraph V} (K : Allocation G)
    (hone : ∀ v ∈ K.C, (K.part v).card = 1) : Nonempty (PerfectPairing G) := by
  classical
  let f : K.C → K.Q := fun c =>
    ⟨Classical.choose (K.part_nonempty c.val c.property),
      K.part_subset c.val c.property (Classical.choose_spec (K.part_nonempty c.val c.property))⟩
  have hf (c : K.C) : (f c).val ∈ K.part c.val :=
    Classical.choose_spec (K.part_nonempty c.val c.property)
  have hi : Function.Injective f := by
    intro c d he
    apply Subtype.ext
    by_contra hn
    have hh := disjoint_left.mp (K.part_disjoint c.val c.property d.val d.property hn)
    exact hh (hf c) ((congrArg Subtype.val he).symm ▸ hf d)
  have hs : Function.Surjective f := by
    intro q
    obtain ⟨c, hc, hqc⟩ := exists_part_owner K q.property
    have he : K.part c = {(f ⟨c, hc⟩).val} := by
      apply (eq_of_subset_of_card_le (singleton_subset_iff.mpr (hf ⟨c, hc⟩)) ?_).symm
      simp [hone c hc]
    refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
    rw [he] at hqc
    exact (mem_singleton.mp hqc).symm
  let e : K.C ≃ K.Q := Equiv.ofBijective f ⟨hi, hs⟩
  exact ⟨pairing_of_partition_equiv G K.C K.Q K.disjoint K.union_eq e
    (fun c => K.part_adj c.val c.property (f c).val (hf c))⟩

theorem half_noncritical_exists_pairing (G : SimpleGraph V) (Δ k : ℕ)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G Δ) (hhalf : Δ ≤ 2 * k + 2)
    (heq : gammaK G k = (Fintype.card V : ℝ) / 2) : Nonempty (PerfectPairing G) := by
  obtain ⟨K, hK⟩ := exists_least_edge_allocation G hno
  apply allocation_single_parts_pairing K
  intro v hv
  exact (half_noncritical_core_rigidity K hK Δ k hhalf hMax heq v hv).1

end DirectionA
