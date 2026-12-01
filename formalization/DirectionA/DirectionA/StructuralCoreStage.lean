import DirectionA.NoncleanDeletionBudget

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ownedCoreDeletion_card_sum {G : SimpleGraph V} (K : Allocation G) (X : Finset V) :
    (ownedCoreDeletion K X).card ≤ ∑ x ∈ X, ((K.part x).card + 1) := by
  classical
  have hu := card_union_le X (X.biUnion K.part)
  have hb := card_biUnion_le (s := X) (t := K.part)
  simp only [ownedCoreDeletion, sum_add_distrib, sum_const, Nat.nsmul_eq_mul, mul_one]
  omega

theorem ownedCoreDeletion_core_iff {G : SimpleGraph V} (K : Allocation G) (X : Finset V) (hX : X ⊆ K.C)
    {u : V} (hu : u ∈ K.C) : u ∈ ownedCoreDeletion K X ↔ u ∈ X := by
  classical
  constructor
  · intro hh
    rcases mem_union.mp hh with hh | hh
    · exact hh
    · obtain ⟨c, hc, huc⟩ := mem_biUnion.mp hh
      exact (disjoint_left.mp K.disjoint hu (K.part_subset c (hX hc) huc)).elim
  · exact fun hh => mem_union_left _ hh

theorem retained_part_disjoint_owned {G : SimpleGraph V} (K : Allocation G) (X : Finset V) (hX : X ⊆ K.C)
    {c : V} (hc : c ∈ K.C) (hkeep : c ∉ X) : Disjoint (K.part c) (ownedCoreDeletion K X) := by
  classical
  apply disjoint_left.mpr
  intro q hq hdel
  rcases mem_union.mp hdel with hqX | hqX
  · exact disjoint_left.mp K.disjoint (hX hqX) (K.part_subset c hc hq)
  · obtain ⟨d, hd, hqd⟩ := mem_biUnion.mp hqX
    have hcd : c ≠ d := by intro he; subst d; exact hkeep hd
    exact disjoint_left.mp (K.part_disjoint c hc d (hX hd) hcd) hq hqd

noncomputable def structuralCoreLabels {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) : Finset V :=
  badCores K Δ k ∪ nonCleanGood G K.C (goodCores K Δ k)

noncomputable def structuralCoreDeletion {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) : Finset V :=
  ownedCoreDeletion K (structuralCoreLabels K Δ k)

theorem structuralCoreLabels_subset {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) :
    structuralCoreLabels K Δ k ⊆ K.C := by
  classical
  apply union_subset
  · exact filter_subset _ _
  · exact (filter_subset _ _).trans (sdiff_subset : goodCores K Δ k ⊆ K.C)

theorem retained_structural_core_clean {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) (u : K.C)
    (hkeep : u.val ∉ structuralCoreDeletion K Δ k) : CleanCoreAt G K.C (goodCores K Δ k) u := by
  classical
  have huL : u.val ∉ structuralCoreLabels K Δ k := by
    intro hh
    exact hkeep (mem_union_left _ hh)
  have huB : u.val ∉ badCores K Δ k := fun hh => huL (mem_union_left _ hh)
  have huGood : u.val ∈ goodCores K Δ k := mem_sdiff.mpr ⟨u.property, huB⟩
  by_contra hn
  apply huL
  apply mem_union_right
  apply mem_filter.mpr
  refine ⟨huGood, ?_⟩
  rintro ⟨huc, hh⟩
  exact hn hh

/-- Original clean components survive whole: every originally reachable
core vertex of a retained core is also retained. -/
theorem retained_original_component_preserved {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    {u x : K.C} (hu : u.val ∉ structuralCoreDeletion K Δ k)
    (hx : (G.induce (K.C : Set V)).Reachable u x) : x.val ∉ structuralCoreDeletion K Δ k := by
  classical
  have hclean := retained_structural_core_clean K Δ k u hu
  have hxGood := hclean.1 x hx
  have hxClean := cleanCoreAt_reachable G K.C (goodCores K Δ k) hclean hx
  intro hdel
  have hxL := (ownedCoreDeletion_core_iff K (structuralCoreLabels K Δ k) (structuralCoreLabels_subset K Δ k) x.property).mp hdel
  rcases mem_union.mp hxL with hxB | hxN
  · exact (mem_sdiff.mp hxGood).2 hxB
  · exact (mem_filter.mp hxN).2 ⟨x.property, hxClean⟩

theorem retained_structural_parts_preserved {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    {c : V} (hc : c ∈ K.C) (hkeep : c ∉ structuralCoreDeletion K Δ k) :
    Disjoint (K.part c) (structuralCoreDeletion K Δ k) := by
  apply retained_part_disjoint_owned K (structuralCoreLabels K Δ k) (structuralCoreLabels_subset K Δ k) hc
  intro hh
  exact hkeep (mem_union_left _ hh)

/-- The structural-core stage including actual bad-core blocks and every
non-clean good-core block. Ownership pollution and external matching are
separate remaining stages. -/
theorem structural_core_deletion_bound {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) :
    ((structuralCoreDeletion K Δ k).card : ℝ) ≤
      (∑ b ∈ badCores K Δ k, (((K.part b).card : ℝ) + 1 +
        (goodSizeCap Δ k : ℝ) * goodDegreeBound Δ k * degreeIn G K.C b)) +
      32 * (Δ : ℝ)^6 * selectionGap K k := by
  classical
  have hB : ((ownedCoreDeletion K (badCores K Δ k)).card : ℝ) ≤
      ∑ b ∈ badCores K Δ k, (((K.part b).card : ℝ) + 1) := by exact_mod_cast ownedCoreDeletion_card_sum K (badCores K Δ k)
  have hN := nonclean_good_deletion_bound K Δ k hlarge
  have hc : (structuralCoreDeletion K Δ k).card ≤
      (ownedCoreDeletion K (badCores K Δ k)).card + (noncleanCoreDeletion K Δ k).card := by
    unfold structuralCoreDeletion structuralCoreLabels
    rw [ownedCoreDeletion_union]
    exact card_union_le _ _
  have hcR : ((structuralCoreDeletion K Δ k).card : ℝ) ≤
      (ownedCoreDeletion K (badCores K Δ k)).card + (noncleanCoreDeletion K Δ k).card := by exact_mod_cast hc
  have he : (∑ b ∈ badCores K Δ k, (((K.part b).card : ℝ) + 1 +
      (goodSizeCap Δ k : ℝ) * goodDegreeBound Δ k * degreeIn G K.C b)) =
      (∑ b ∈ badCores K Δ k, (((K.part b).card : ℝ) + 1)) +
        (goodSizeCap Δ k : ℝ) * goodDegreeBound Δ k *
          (∑ b ∈ badCores K Δ k, (degreeIn G K.C b : ℝ)) := by
    simp only [sum_add_distrib, mul_sum]
  rw [he]
  linarith

end DirectionA
