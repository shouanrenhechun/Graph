import DirectionA.CriticalCore

namespace DirectionA
open Finset ForestBipartite DominationTransfer
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem critical_positive_neighbors {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) {u : V}
    (hu : u ∈ criticalPositiveCore K) :
    neighbors G (criticalPositiveCore K) u = neighbors G K.C u := by
  classical
  ext v
  constructor
  · intro h
    obtain ⟨hv,huv⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp hv).1,huv⟩
  · intro h
    obtain ⟨hv,huv⟩ := mem_filter.mp h
    have ht := (critical_core_edge_types K hK k hMax heq (mem_filter.mp hu).1 hv huv).2.1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hv,ht⟩,huv⟩

theorem critical_positive_closed {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) {u : V}
    (hu : u ∈ criticalPositiveCore K) :
    closedWithin G (criticalPositiveCore K) u = closedWithin G K.C u := by
  unfold closedWithin
  rw [critical_positive_neighbors K hK k hMax heq hu]

theorem critical_positive_twins {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) : TwinEdges G (criticalPositiveCore K) := by
  classical
  intro u hu v hv hadj
  rw [critical_positive_closed K hK k hMax heq hu,critical_positive_closed K hK k hMax heq hv]
  exact critical_core_twin_edges K hK k hMax heq u (mem_filter.mp hu).1 v (mem_filter.mp hv).1 hadj

theorem critical_positive_reachable_iff {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2)
    (u v : {x // x ∈ (criticalPositiveCore K : Set V)}) :
    (G.induce (criticalPositiveCore K : Set V)).Reachable u v ↔
      v.val ∈ closedWithin G K.C u.val := by
  rw [core_reachable_iff (critical_positive_twins K hK k hMax heq),
    critical_positive_closed K hK k hMax heq u.property]

theorem clique_fin_iso (G : SimpleGraph V) (B : Finset V) (m : ℕ) (hc : B.card = m)
    (hcl : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y) :
    Nonempty ((⊤ : SimpleGraph (Fin m)) ≃g G.induce (B : Set V)) := by
  classical
  let e : Fin m ≃ B := (Fintype.equivFinOfCardEq (by simpa using hc : Fintype.card B = m)).symm
  refine ⟨{toEquiv := e, map_rel_iff' := ?_}⟩
  intro i j
  change G.Adj (e i).val (e j).val ↔ i ≠ j
  constructor
  · intro h he
    subst j
    exact h.ne rfl
  · intro hij
    apply hcl _ (e i).property _ (e j).property
    exact fun he => hij (e.injective (Subtype.ext he))

/-- B is exactly the genuine reachable component inside the positive core,
and G[B] has a vertex-bijection isomorphism with K_(2k+2). -/
theorem critical_positive_component {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2)
    (u : {x // x ∈ (criticalPositiveCore K : Set V)}) :
    (closedWithin G K.C u.val).card = 2*k+2 ∧
    (∀ v : {x // x ∈ (criticalPositiveCore K : Set V)},
      (G.induce (criticalPositiveCore K : Set V)).Reachable u v ↔ v.val ∈ closedWithin G K.C u.val) ∧
    Nonempty ((⊤ : SimpleGraph (Fin (2*k+2))) ≃g G.induce (closedWithin G K.C u.val : Set V)) := by
  have hb := critical_positive_block K hK k hMax heq u.property
  exact ⟨hb.1,critical_positive_reachable_iff K hK k hMax heq u,
    clique_fin_iso G _ (2*k+2) hb.1 hb.2.2⟩

end DirectionA
