import DirectionA.GraphPolynomialGain

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem graph_polynomial_surplus_one_side (G : SimpleGraph V) (C : Finset V) (k D : ℕ)
    (w : V → ℝ) (wmin : ℝ) {u v x : V} (huC : u ∈ C) (hvC : v ∈ C) (hAdj : G.Adj u v)
    (hx : x ∈ (neighbors G C u).erase v) (hx' : x ∉ (neighbors G C v).erase u)
    (hd : 2 * k + 2 ≤ degreeIn G C u) (hdu : degreeIn G C u ≤ D) (hdv : degreeIn G C v ≤ D)
    (hwmin : 0 ≤ wmin) (hw : wmin ≤ w u) :
    uniformSwitchCoefficient D k wmin ≤ selectionSurplus G C k w := by
  have hr : (swapBlock G C u v).card ≤ 2 * D := by
    have hh := swapBlock_card_bound G C huC hvC hAdj
    omega
  exact (graph_polynomial_gain_one_side G C k D w wmin hvC hAdj hx hx' hd hdu hr hwmin hw).trans
    (graph_integral_gain_bound G C k w huC hvC hAdj)

/-- The private neighbour may be on either side of a non-twin edge. -/
theorem non_twin_polynomial_surplus (G : SimpleGraph V) (C : Finset V) (k D : ℕ)
    (w : V → ℝ) (wmin : ℝ) {u v : V} (huC : u ∈ C) (hvC : v ∈ C) (hAdj : G.Adj u v)
    (hdu0 : 2 * k + 2 ≤ degreeIn G C u) (hdv0 : 2 * k + 2 ≤ degreeIn G C v)
    (hdu : degreeIn G C u ≤ D) (hdv : degreeIn G C v ≤ D)
    (hwmin : 0 ≤ wmin) (hwu : wmin ≤ w u) (hwv : wmin ≤ w v)
    (hne : closedWithin G C u ≠ closedWithin G C v) :
    uniformSwitchCoefficient D k wmin ≤ selectionSurplus G C k w := by
  classical
  let A := (neighbors G C u).erase v
  let B := (neighbors G C v).erase u
  have hvN : v ∈ neighbors G C u := mem_filter.mpr ⟨hvC, hAdj⟩
  have huN : u ∈ neighbors G C v := mem_filter.mpr ⟨huC, hAdj.symm⟩
  have hAB : A ≠ B := by
    intro he
    apply hne
    unfold closedWithin
    rw [← insert_erase hvN, ← insert_erase huN]
    change insert u (insert v A) = insert v (insert u B)
    rw [he, insert_comm]
  by_cases hsub : A ⊆ B
  · have hn : ¬ B ⊆ A := fun hh => hAB (Subset.antisymm hsub hh)
    obtain ⟨x, hx, hx'⟩ : ∃ x ∈ B, x ∉ A := by
      by_contra hh
      push Not at hh
      exact hn hh
    exact graph_polynomial_surplus_one_side G C k D w wmin hvC huC hAdj.symm
      hx hx' hdv0 hdv hdu hwmin hwv
  · obtain ⟨x, hx, hx'⟩ : ∃ x ∈ A, x ∉ B := by
      by_contra hh
      push Not at hh
      exact hsub hh
    exact graph_polynomial_surplus_one_side G C k D w wmin huC hvC hAdj
      hx hx' hdu0 hdu hdv hwmin hwu

/-- O.12 now bounds the actual repair gain of each non-twin graph edge. -/
theorem non_twin_graph_polynomial_gain (G : SimpleGraph V) (C : Finset V) (k D : ℕ)
    (w : V → ℝ) (wmin : ℝ) {u v : V} (huC : u ∈ C) (hvC : v ∈ C) (hAdj : G.Adj u v)
    (hdu0 : 2 * k + 2 ≤ degreeIn G C u) (hdv0 : 2 * k + 2 ≤ degreeIn G C v)
    (hdu : degreeIn G C u ≤ D) (hdv : degreeIn G C v ≤ D)
    (hwmin : 0 ≤ wmin) (hwu : wmin ≤ w u) (hwv : wmin ≤ w v)
    (hne : closedWithin G C u ≠ closedWithin G C v) :
    uniformSwitchCoefficient D k wmin ≤
      graphPrefixIntegral G C k w u v / ((swapBlock G C u v).card : ℝ) := by
  classical
  let A := (neighbors G C u).erase v
  let B := (neighbors G C v).erase u
  have hvN : v ∈ neighbors G C u := mem_filter.mpr ⟨hvC, hAdj⟩
  have huN : u ∈ neighbors G C v := mem_filter.mpr ⟨huC, hAdj.symm⟩
  have hAB : A ≠ B := by
    intro he
    apply hne
    unfold closedWithin
    rw [← insert_erase hvN, ← insert_erase huN]
    change insert u (insert v A) = insert v (insert u B)
    rw [he, insert_comm]
  have hr : (swapBlock G C u v).card ≤ 2 * D := by
    have hh := swapBlock_card_bound G C huC hvC hAdj
    omega
  by_cases hsub : A ⊆ B
  · have hn : ¬ B ⊆ A := fun hh => hAB (Subset.antisymm hsub hh)
    obtain ⟨x, hx, hx'⟩ : ∃ x ∈ B, x ∉ A := by
      by_contra hh
      push Not at hh
      exact hn hh
    rw [graph_integral_gain_comm G C k w hAdj.ne]
    have hr' : (swapBlock G C v u).card ≤ 2 * D := by rwa [swapBlock_comm G C v u]
    exact graph_polynomial_gain_one_side G C k D w wmin huC hAdj.symm hx hx' hdv0 hdv hr' hwmin hwv
  · obtain ⟨x, hx, hx'⟩ : ∃ x ∈ A, x ∉ B := by
      by_contra hh
      push Not at hh
      exact hsub hh
    exact graph_polynomial_gain_one_side G C k D w wmin hvC hAdj hx hx' hdu0 hdu hr hwmin hwu

theorem allocation_polynomial_budget {G : SimpleGraph V} (K : Allocation G) (Δ k D : ℕ)
    (wmin : ℝ) {u v : V} (hu : u ∈ K.C) (hv : v ∈ K.C) (hAdj : G.Adj u v)
    (hdu0 : 2 * k + 2 ≤ degreeIn G K.C u) (hdv0 : 2 * k + 2 ≤ degreeIn G K.C v)
    (hdu : degreeIn G K.C u ≤ D) (hdv : degreeIn G K.C v ≤ D)
    (hwmin : 0 ≤ wmin) (hwu : wmin ≤ (K.part u).card - (1 : ℝ))
    (hwv : wmin ≤ (K.part v).card - (1 : ℝ))
    (hne : closedWithin G K.C u ≠ closedWithin G K.C v) :
    (∑ c ∈ K.C, localLoss Δ k (K.part c).card (degreeIn G K.C c)) +
      uniformSwitchCoefficient D k wmin ≤ deficit G Δ k := by
  have hh := non_twin_polynomial_surplus G K.C k D
    (fun c => (K.part c).card - (1 : ℝ)) wmin hu hv hAdj hdu0 hdv0 hdu hdv hwmin hwu hwv hne
  change _ ≤ selectionGap K k at hh
  have hb := allocation_budget K Δ k
  linarith

/-- A polynomial-strength replacement for the earlier factorial margin. -/
theorem good_edge_polynomial_deficit_margin {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ)
    {u v : V} (hu : u ∈ K.C) (hv : v ∈ K.C) (hAdj : G.Adj u v)
    (hgu : (K.part u).card ∈ optimalParameters Δ k ∧ degreeIn G K.C u + (K.part u).card = Δ)
    (hgv : (K.part v).card ∈ optimalParameters Δ k ∧ degreeIn G K.C v + (K.part v).card = Δ)
    (hne : closedWithin G K.C u ≠ closedWithin G K.C v) :
    ((k : ℝ) + 1) / (4 * Δ * ((Δ : ℝ)^2 - 1)) ≤ deficit G Δ k := by
  classical
  have hau := optimal_parameter_bounds Δ k _ hlarge hgu.1
  have hav := optimal_parameter_bounds Δ k _ hlarge hgv.1
  have hdu0 : 2 * k + 2 ≤ degreeIn G K.C u := by omega
  have hdv0 : 2 * k + 2 ≤ degreeIn G K.C v := by omega
  have hdu : degreeIn G K.C u ≤ Δ := by have hh := K.local_degree_bound Δ hΔ u hu; omega
  have hdv : degreeIn G K.C v ≤ Δ := by have hh := K.local_degree_bound Δ hΔ v hv; omega
  have hwu : (1 : ℝ) ≤ (K.part u).card - (1 : ℝ) := by
    have hh : (2 : ℝ) ≤ (K.part u).card := by exact_mod_cast hau.1
    linarith
  have hwv : (1 : ℝ) ≤ (K.part v).card - (1 : ℝ) := by
    have hh : (2 : ℝ) ≤ (K.part v).card := by exact_mod_cast hav.1
    linarith
  have hb := allocation_polynomial_budget K Δ k Δ 1 hu hv hAdj hdu0 hdv0 hdu hdv
    (by norm_num) hwu hwv hne
  have hL : 0 ≤ ∑ c ∈ K.C, localLoss Δ k (K.part c).card (degreeIn G K.C c) := by
    apply sum_nonneg
    intro c hc
    exact localLoss_nonneg Δ k _ _ (card_pos.mpr (K.part_nonempty c hc)) (K.local_degree_bound Δ hΔ c hc)
  simp only [uniformSwitchCoefficient, one_mul] at hb
  linarith

theorem polynomial_near_equality_good_edges_twins {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ)
    (hsmall : deficit G Δ k < ((k : ℝ) + 1) / (4 * Δ * ((Δ : ℝ)^2 - 1))) :
    ∀ u ∈ K.C, ∀ v ∈ K.C, G.Adj u v →
      ((K.part u).card ∈ optimalParameters Δ k ∧ degreeIn G K.C u + (K.part u).card = Δ) →
      ((K.part v).card ∈ optimalParameters Δ k ∧ degreeIn G K.C v + (K.part v).card = Δ) →
      closedWithin G K.C u = closedWithin G K.C v := by
  intro u hu v hv hAdj hgu hgv
  by_contra hne
  exact (not_le_of_gt hsmall) (good_edge_polynomial_deficit_margin K Δ k hlarge hΔ hu hv hAdj hgu hgv hne)

end DirectionA
