import DirectionA.CriticalPurificationBudget

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem critical_good_private {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hK : IsLeastEdgeMinimumCore G K.C) {c : V} (hc : c ∈ criticalGoodCores K k) :
    externalPrivateNeighbors G K.C c = K.part c := by
  obtain ⟨hcC,ha,hd⟩ := mem_filter.mp hc
  exact least_edge_allocation_two_part_private K hK hcC (by rw [hd]; omega) ha

theorem critical_good_saturated {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hMax : MaxDegreeLE G (2*k+3)) {c : V} (hc : c ∈ criticalGoodCores K k) :
    neighbors G univ c = neighbors G K.C c ∪ K.part c := by
  obtain ⟨hcC,ha,hd⟩ := mem_filter.mp hc
  exact saturated_neighbors K (2*k+3) hMax hcC (by omega)

theorem critical_retained_core_types {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    {c : V} (hc : c ∈ K.C) (hkeep : c ∉ criticalPurificationDeletion K k) :
    (K.part c).card = 1 ∨
      c ∈ criticalGoodCores K k ∧ CleanCoreAt G K.C (criticalGoodCores K k) ⟨c,hc⟩ := by
  have hn : c ∉ criticalPurificationLabels K k := fun hh => hkeep (mem_union_left _ hh)
  by_cases ha : (K.part c).card = 1
  · exact Or.inl ha
  have hg : c ∈ criticalGoodCores K k := by
    by_contra hcg
    exact hn (mem_union_left _ (mem_filter.mpr ⟨hc,ha,hcg⟩))
  refine Or.inr ⟨hg,?_⟩
  by_contra hnc
  apply hn
  exact mem_union_right _ (mem_filter.mpr ⟨hg,fun ⟨_,hh⟩ => hnc hh⟩)

theorem critical_zero_core_not_label {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    {c : V} (hc : c ∈ criticalZeroCore K) : c ∉ criticalPurificationLabels K k := by
  intro hlabel
  have ha := (mem_filter.mp hc).2
  rcases mem_union.mp hlabel with hb | hn
  · exact (mem_filter.mp hb).2.1 ha
  · have hg := (mem_filter.mp hn).1
    have ha2 := (mem_filter.mp hg).2.1
    omega

theorem critical_zero_vertices_preserved {G : SimpleGraph V} (K : Allocation G) (k : ℕ) :
    Disjoint (criticalZeroVertices K) (criticalPurificationDeletion K k) := by
  apply disjoint_left.mpr
  intro x hx hdel
  rcases mem_union.mp hx with hxC | hxP
  · exact critical_zero_core_not_label K k hxC
      ((ownedCoreDeletion_core_iff K _ (critical_purification_labels_subset K k)
        (mem_filter.mp hxC).1).mp hdel)
  · obtain ⟨c,hc,hxc⟩ := mem_biUnion.mp hxP
    exact disjoint_left.mp
      (retained_part_disjoint_owned K _ (critical_purification_labels_subset K k)
        (mem_filter.mp hc).1 (critical_zero_core_not_label K k hc)) hxc hdel

theorem critical_clean_core_not_deleted {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (c : K.C) (hc : CleanCoreAt G K.C (criticalGoodCores K k) c) :
    c.val ∉ criticalPurificationDeletion K k := by
  intro hdel
  have hl := (ownedCoreDeletion_core_iff K _ (critical_purification_labels_subset K k) c.property).mp hdel
  have hg := hc.1 c (SimpleGraph.Reachable.refl c)
  rcases mem_union.mp hl with hb | hn
  · exact (mem_filter.mp hb).2.2 hg
  · exact (mem_filter.mp hn).2 ⟨c.property,hc⟩

/-- The complete original core component and all its original assigned points
are retained, not just the component as recomputed after deleting vertices. -/
theorem critical_clean_block_retained {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (c : K.C) (hc : CleanCoreAt G K.C (criticalGoodCores K k) c) :
    Disjoint (fullBlock K c.val) (criticalPurificationDeletion K k) := by
  apply disjoint_left.mpr
  intro x hx hdel
  rcases mem_union.mp hx with hxC | hxP
  · let d : K.C := ⟨x,closedWithin_subset c.property hxC⟩
    have hd := (clean_reachable_iff_closed G K.C _ hc d).mpr hxC
    exact critical_clean_core_not_deleted K k d (cleanCoreAt_reachable G K.C _ hc hd) hdel
  · obtain ⟨d,hd,hxd⟩ := mem_biUnion.mp hxP
    have hdC := closedWithin_subset c.property hd
    let d' : K.C := ⟨d,hdC⟩
    have hdR := (clean_reachable_iff_closed G K.C _ hc d').mpr hd
    have hdclean := cleanCoreAt_reachable G K.C _ hc hdR
    have hdkeep := critical_clean_core_not_deleted K k d' hdclean
    have hn : d ∉ criticalPurificationLabels K k := fun hh => hdkeep (mem_union_left _ hh)
    exact disjoint_left.mp
      (retained_part_disjoint_owned K _ (critical_purification_labels_subset K k) hdC hn) hxd hdel

theorem critical_clean_core_component_iso {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (c : K.C) (hc : CleanCoreAt G K.C (criticalGoodCores K k) c) :
    (closedWithin G K.C c.val).card = 2*k+2 ∧
      Nonempty ((⊤ : SimpleGraph (Fin (2*k+2))) ≃g G.induce (closedWithin G K.C c.val : Set V)) := by
  have hg := hc.1 c (SimpleGraph.Reachable.refl c)
  have hcard : (closedWithin G K.C c.val).card = 2*k+2 := by
    rw [card_closedWithin,(mem_filter.mp hg).2.2]
  refine ⟨hcard,clique_fin_iso G _ _ hcard ?_⟩
  intro x hx y hy hxy
  let x' : K.C := ⟨x,closedWithin_subset c.property hx⟩
  let y' : K.C := ⟨y,closedWithin_subset c.property hy⟩
  exact hc.2 x' y' ((clean_reachable_iff_closed G K.C _ hc x').mpr hx)
    ((clean_reachable_iff_closed G K.C _ hc y').mpr hy) (fun he => hxy (congrArg Subtype.val he))

/-- No equality hypothesis: good retained cores have actual original private
pairs and saturated neighborhoods, before later external-edge deletions. -/
theorem critical_clean_private_blocks {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G (2*k+3))
    (c : K.C) (hc : CleanCoreAt G K.C (criticalGoodCores K k) c) :
    ∀ d ∈ closedWithin G K.C c.val, (K.part d).card = 2 ∧
      externalPrivateNeighbors G K.C d = K.part d ∧
      neighbors G univ d = neighbors G K.C d ∪ K.part d := by
  intro d hd
  have hg := clean_closed_good G K.C _ hc hd
  exact ⟨(mem_filter.mp hg).2.1,critical_good_private K k hK hg,critical_good_saturated K k hMax hg⟩

/-- The actual zero-weight induced graph is already in the ordinary
half-equality family, by the general minimum-core replacement theorem. -/
theorem critical_zero_models_without_equality {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hK : IsMinimumDominatingCore G K.C) (hMax : MaxDegreeLE G (2*k+3)) :
    ∀ u, HalfComponentModel
      ((G.induce (criticalZeroVertices K : Set V)).induce
        {z | (G.induce (criticalZeroVertices K : Set V)).Reachable u z}) (2*k+3) :=
  ordinary_half_model_classification _ (2*k+3) (by omega) (critical_zero_no_isolates K)
    (maxDegree_induce _ _ hMax) (minimum_core_single_part_half_lower K hK)

/-- H.14's full first-stage output. It does not claim external edges between
positive blocks, or between positive external vertices and zero blocks, are gone. -/
theorem exists_critical_core_purification (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G (2*k+3)) :
    ∃ K : Allocation G, ∃ X : Finset V, IsLeastEdgeMinimumCore G K.C ∧
      X = criticalPurificationDeletion K k ∧ (X.card:ℝ) ≤ criticalPurificationCoefficient k*halfDeficit G k ∧
      Disjoint (criticalZeroVertices K) X ∧
      ∀ c : K.C, c.val ∉ X → ((K.part c.val).card = 1 ∧ degreeIn G K.C c.val = 0) ∨
        (CleanCoreAt G K.C (criticalGoodCores K k) c ∧
          (closedWithin G K.C c.val).card = 2*k+2 ∧
          Nonempty ((⊤ : SimpleGraph (Fin (2*k+2))) ≃g G.induce (closedWithin G K.C c.val : Set V)) ∧
          Disjoint (fullBlock K c.val) X) := by
  obtain ⟨K,hK⟩ := exists_least_edge_allocation G hno
  refine ⟨K,criticalPurificationDeletion K k,hK,rfl,
    critical_purification_deletion_budget K k hk hK hMax,critical_zero_vertices_preserved K k,?_⟩
  intro c hc
  rcases critical_retained_core_types K k c.property hc with ha | ⟨_,hclean⟩
  · exact Or.inl ⟨ha,least_edge_allocation_one_part_isolated K hK c.property ha⟩
  · have hi := critical_clean_core_component_iso K k c hclean
    exact Or.inr ⟨hclean,hi.1,hi.2,critical_clean_block_retained K k c hclean⟩

end DirectionA
