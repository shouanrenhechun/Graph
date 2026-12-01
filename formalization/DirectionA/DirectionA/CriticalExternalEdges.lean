import DirectionA.CriticalBlockChoices

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem equality_optimum_no_uncovered_edge {G : SimpleGraph V} (K : Allocation G)
    (Δ k : ℕ) (hMax : MaxDegreeLE G Δ) (hz : deficit G Δ k = 0)
    {A : Finset V} (hA : CoreOptimum K k A) {x y : V}
    (hx : x ∈ K.Q) (hy : y ∈ K.Q) (hxy : G.Adj x y)
    (hnx : ∀ a ∈ A, ¬ G.Adj a x) (hny : ∀ a ∈ A, ¬ G.Adj a y) : False := by
  obtain ⟨D,hdom,hdeg,hcard⟩ := complete_property_strict_edge K (DegenerateOn G k)
    (degenerate_closed G k) A hA.1 hA.2.1 hA.2.2.1 hx hy hxy hnx hny
  rw [hA.2.2.2] at hcard
  have hg : (gammaK G k : ℝ) ≤ D.card := by
    exact_mod_cast gamma_le G (DegenerateOn G k) (exists_degenerate_dominating G k) hdom hdeg
  have he := equality_gamma_beta K Δ k hMax hz
  linarith

theorem critical_external_edge_exclusion {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) {u v x y : V}
    (hu : u ∈ criticalPositiveCore K) (hv : v ∈ criticalPositiveCore K)
    (hx : x ∈ K.part u) (hy : y ∈ K.part v)
    (hallow : 1 ≤ k ∨ u = v ∨ closedWithin G K.C u ≠ closedWithin G K.C v) :
    ¬ G.Adj x y := by
  classical
  intro hxy
  obtain ⟨A,hA,hnu,hnv⟩ := critical_choice_avoiding_two K hK k hMax heq hu hv hallow
  have hxu : x ∈ externalPrivateNeighbors G K.C u :=
    (critical_positive_private K hK k hMax heq hu).symm ▸ hx
  have hyv : y ∈ externalPrivateNeighbors G K.C v :=
    (critical_positive_private K hK k hMax heq hv).symm ▸ hy
  have hpux := (mem_externalPrivateNeighbors G K.C u x).mp hxu
  have hpvy := (mem_externalPrivateNeighbors G K.C v y).mp hyv
  have hz : deficit G (2*k+3) k = 0 := by
    rw [deficit_eq_half (2*k+3) k (by omega),halfDeficit,heq]; ring
  exact equality_optimum_no_uncovered_edge K (2*k+3) k hMax hz hA
    (K.part_subset u (mem_filter.mp hu).1 hx) (K.part_subset v (mem_filter.mp hv).1 hy) hxy
    (fun a ha hadj => hnu (hpux.2.2 a (hA.1 ha) hadj ▸ ha))
    (fun a ha hadj => hnv (hpvy.2.2 a (hA.1 ha) hadj ▸ ha))

theorem critical_different_blocks_no_external_edge {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) {u v : V}
    (hu : u ∈ criticalPositiveCore K) (hv : v ∈ criticalPositiveCore K)
    (hB : closedWithin G K.C u ≠ closedWithin G K.C v) :
    ∀ x ∈ K.part u, ∀ y ∈ K.part v, ¬ G.Adj x y := by
  intro x hx y hy
  exact critical_external_edge_exclusion K hK k hMax heq hu hv hx hy (Or.inr (Or.inr hB))

theorem critical_positive_external_independent {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hk : 1 ≤ k) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) :
    ∀ u ∈ criticalPositiveCore K, ∀ v ∈ criticalPositiveCore K,
      ∀ x ∈ K.part u, ∀ y ∈ K.part v, ¬ G.Adj x y := by
  intro u hu v hv x hx y hy
  exact critical_external_edge_exclusion K hK k hMax heq hu hv hx hy (Or.inl hk)

end DirectionA
