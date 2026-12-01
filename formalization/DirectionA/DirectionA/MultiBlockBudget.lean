import DirectionA.DisjointLocalRepairs

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]

theorem local_repairGain_sum (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) (hAdj : G.Adj u v) :
    (∑ π : Orders V, repairGain (rankWeight G C k w) (localSwap (swapBlock G C u v) u v) π) =
      (Fintype.card (Orders V) : ℝ) *
        (graphPrefixIntegral G C k w u v / ((swapBlock G C u v).card : ℝ)) := by
  classical
  have hh := involution_gain_sum (rankWeight G C k w)
    (localSwapEquiv (swapBlock G C u v) u v) (localSwap_involutive _ u v)
  simp only [localSwapEquiv_apply, localSwap_absolute_difference G C k w _ hu hv hAdj] at hh
  change 2 * (∑ π : Orders V, repairGain (rankWeight G C k w)
    (localSwap (swapBlock G C u v) u v) π) = ∑ π : Orders V, activeEdgeJump G C k w u v π at hh
  rw [graph_integral_eq_global_gain G C k w hAdj.ne]
  letI : Nonempty (Orders V) := ⟨Fintype.equivFin V⟩
  have hn : (Fintype.card (Orders V) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have he : (Fintype.card (Orders V) : ℝ) *
      ((∑ π : Orders V, activeEdgeJump G C k w u v π) /
        (2 * (Fintype.card (Orders V) : ℝ))) =
      (∑ π : Orders V, activeEdgeJump G C k w u v π) / 2 := by field_simp
  rw [he]
  linarith

/-- An actual order realizes every original positive local gain at once. -/
theorem exists_disjoint_graph_repair (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    (s : Finset ι) (u v : ι → V)
    (hu : ∀ i ∈ s, u i ∈ C) (hv : ∀ i ∈ s, v i ∈ C) (hAdj : ∀ i ∈ s, G.Adj (u i) (v i))
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (swapBlock G C (u i) (v i)) (swapBlock G C (u j) (v j)))
    (π : Orders V) : ∃ τ : Orders V, rankWeight G C k w τ = rankWeight G C k w π +
      ∑ i ∈ s, repairGain (rankWeight G C k w) (localSwap (swapBlock G C (u i) (v i)) (u i) (v i)) π := by
  apply exists_independent_repair
  intro i hi j hj hne ρ
  exact disjoint_local_repairGain G C k w (hu j hj) (hv j hj) (hAdj j hj)
    (hdis j hj i hi hne.symm) ρ

/-- Exact O.13-type budget for arbitrary disjoint local blocks. -/
theorem disjoint_graph_gain_budget (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    (s : Finset ι) (u v : ι → V)
    (hu : ∀ i ∈ s, u i ∈ C) (hv : ∀ i ∈ s, v i ∈ C) (hAdj : ∀ i ∈ s, G.Adj (u i) (v i))
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (swapBlock G C (u i) (v i)) (swapBlock G C (u j) (v j))) :
    (∑ i ∈ s, graphPrefixIntegral G C k w (u i) (v i) /
      ((swapBlock G C (u i) (v i)).card : ℝ)) ≤ selectionSurplus G C k w := by
  classical
  let B := beta C (DegenerateOn G k) (degenerate_empty G k) w
  have hp : ∀ π : Orders V,
      (∑ i ∈ s, repairGain (rankWeight G C k w) (localSwap (swapBlock G C (u i) (v i)) (u i) (v i)) π) ≤
        B - rankWeight G C k w π := by
    intro π
    obtain ⟨τ, hτ⟩ := exists_disjoint_graph_repair G C k w s u v hu hv hAdj hdis π
    have hh := rankWeight_le_beta G C k w τ
    change _ ≤ B at hh
    linarith
  have hs : (∑ π : Orders V, ∑ i ∈ s,
      repairGain (rankWeight G C k w) (localSwap (swapBlock G C (u i) (v i)) (u i) (v i)) π) ≤
      ∑ π : Orders V, (B - rankWeight G C k w π) := sum_le_sum (fun π _ => hp π)
  change _ ≤ ∑ π : Orders V,
    (beta C (DegenerateOn G k) (degenerate_empty G k) w - rankWeight G C k w π) at hs
  rw [rank_deficit_sum, sum_comm] at hs
  have he : (∑ i ∈ s, ∑ π : Orders V,
      repairGain (rankWeight G C k w) (localSwap (swapBlock G C (u i) (v i)) (u i) (v i)) π) =
      (Fintype.card (Orders V) : ℝ) * ∑ i ∈ s,
        graphPrefixIntegral G C k w (u i) (v i) / ((swapBlock G C (u i) (v i)).card : ℝ) := by
    rw [mul_sum]
    exact sum_congr rfl (fun i hi => local_repairGain_sum G C k w (hu i hi) (hv i hi) (hAdj i hi))
  rw [he] at hs
  letI : Nonempty (Orders V) := ⟨Fintype.equivFin V⟩
  have hn : (0 : ℝ) < Fintype.card (Orders V) := by exact_mod_cast Fintype.card_pos
  nlinarith

theorem allocation_disjoint_integral_budget {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (s : Finset ι) (u v : ι → V)
    (hu : ∀ i ∈ s, u i ∈ K.C) (hv : ∀ i ∈ s, v i ∈ K.C) (hAdj : ∀ i ∈ s, G.Adj (u i) (v i))
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (swapBlock G K.C (u i) (v i)) (swapBlock G K.C (u j) (v j))) :
    (∑ c ∈ K.C, localLoss Δ k (K.part c).card (degreeIn G K.C c)) +
      (∑ i ∈ s, graphPrefixIntegral G K.C k (fun c => (K.part c).card - (1 : ℝ)) (u i) (v i) /
        ((swapBlock G K.C (u i) (v i)).card : ℝ)) ≤ deficit G Δ k := by
  have hh := disjoint_graph_gain_budget G K.C k (fun c => (K.part c).card - (1 : ℝ)) s u v hu hv hAdj hdis
  change _ ≤ selectionGap K k at hh
  have hb := allocation_budget K Δ k
  linarith

theorem disjoint_polynomial_surplus (G : SimpleGraph V) (C : Finset V) (k D : ℕ) (w : V → ℝ)
    (wmin : ℝ) (s : Finset ι) (u v : ι → V)
    (hu : ∀ i ∈ s, u i ∈ C) (hv : ∀ i ∈ s, v i ∈ C) (hAdj : ∀ i ∈ s, G.Adj (u i) (v i))
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (swapBlock G C (u i) (v i)) (swapBlock G C (u j) (v j)))
    (hdu0 : ∀ i ∈ s, 2 * k + 2 ≤ degreeIn G C (u i))
    (hdv0 : ∀ i ∈ s, 2 * k + 2 ≤ degreeIn G C (v i))
    (hdu : ∀ i ∈ s, degreeIn G C (u i) ≤ D) (hdv : ∀ i ∈ s, degreeIn G C (v i) ≤ D)
    (hwmin : 0 ≤ wmin) (hwu : ∀ i ∈ s, wmin ≤ w (u i)) (hwv : ∀ i ∈ s, wmin ≤ w (v i))
    (hne : ∀ i ∈ s, closedWithin G C (u i) ≠ closedWithin G C (v i)) :
    (s.card : ℝ) * uniformSwitchCoefficient D k wmin ≤ selectionSurplus G C k w := by
  have hh : (∑ i ∈ s, uniformSwitchCoefficient D k wmin) ≤
      ∑ i ∈ s, graphPrefixIntegral G C k w (u i) (v i) / ((swapBlock G C (u i) (v i)).card : ℝ) := by
    apply sum_le_sum
    intro i hi
    exact non_twin_graph_polynomial_gain G C k D w wmin (hu i hi) (hv i hi) (hAdj i hi)
      (hdu0 i hi) (hdv0 i hi) (hdu i hi) (hdv i hi) hwmin (hwu i hi) (hwv i hi) (hne i hi)
  have hb := disjoint_graph_gain_budget G C k w s u v hu hv hAdj hdis
  simpa only [sum_const, nsmul_eq_mul] using hh.trans hb

theorem allocation_disjoint_polynomial_budget {G : SimpleGraph V} (K : Allocation G) (Δ k D : ℕ)
    (wmin : ℝ) (s : Finset ι) (u v : ι → V)
    (hu : ∀ i ∈ s, u i ∈ K.C) (hv : ∀ i ∈ s, v i ∈ K.C) (hAdj : ∀ i ∈ s, G.Adj (u i) (v i))
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (swapBlock G K.C (u i) (v i)) (swapBlock G K.C (u j) (v j)))
    (hdu0 : ∀ i ∈ s, 2 * k + 2 ≤ degreeIn G K.C (u i))
    (hdv0 : ∀ i ∈ s, 2 * k + 2 ≤ degreeIn G K.C (v i))
    (hdu : ∀ i ∈ s, degreeIn G K.C (u i) ≤ D) (hdv : ∀ i ∈ s, degreeIn G K.C (v i) ≤ D)
    (hwmin : 0 ≤ wmin) (hwu : ∀ i ∈ s, wmin ≤ (K.part (u i)).card - (1 : ℝ))
    (hwv : ∀ i ∈ s, wmin ≤ (K.part (v i)).card - (1 : ℝ))
    (hne : ∀ i ∈ s, closedWithin G K.C (u i) ≠ closedWithin G K.C (v i)) :
    (∑ c ∈ K.C, localLoss Δ k (K.part c).card (degreeIn G K.C c)) +
      (s.card : ℝ) * uniformSwitchCoefficient D k wmin ≤ deficit G Δ k := by
  have hh := disjoint_polynomial_surplus G K.C k D (fun c => (K.part c).card - (1 : ℝ))
    wmin s u v hu hv hAdj hdis hdu0 hdv0 hdu hdv hwmin hwu hwv hne
  change _ ≤ selectionGap K k at hh
  have hb := allocation_budget K Δ k
  linarith

end DirectionA
