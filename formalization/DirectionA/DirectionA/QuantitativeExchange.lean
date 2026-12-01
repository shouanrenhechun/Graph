import DirectionA.RankExchange
import DirectionA.StabilityBudget

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def selectionSurplus (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ) : ℝ :=
  beta C (DegenerateOn G k) (degenerate_empty G k) w -
    ∑ v ∈ C, w v * selectionProbability k (degreeIn G C v)

theorem rankWeight_le_beta (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    (π : Orders V) : rankWeight G C k w π ≤ beta C (DegenerateOn G k) (degenerate_empty G k) w := by
  classical
  have hmem : rankSelection G C k π ∈ feasibleSelections C (DegenerateOn G k) := by
    simp only [feasibleSelections, mem_filter, mem_powerset]
    exact ⟨filter_subset _ _, rankSelection_degenerate G C k π⟩
  exact Finset.le_sup' (fun F : Finset V => ∑ v ∈ F, w v) hmem

theorem rank_deficit_sum (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ) :
    (∑ π : Orders V, (beta C (DegenerateOn G k) (degenerate_empty G k) w - rankWeight G C k w π)) =
      (Fintype.card (Orders V) : ℝ) * selectionSurplus G C k w := by
  classical
  rw [sum_sub_distrib, rankWeight_sum]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  unfold selectionSurplus
  ring

/-- A finite, exact averaging bound for any bijective repair of orders.
No independence assumption and no unproved probability lemma is used. -/
theorem repair_average_gain (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    (σ : Orders V ≃ Orders V) :
    (∑ π : Orders V, |rankWeight G C k w π - rankWeight G C k w (σ π)|) ≤
      2 * (Fintype.card (Orders V) : ℝ) * selectionSurplus G C k w := by
  classical
  let B := beta C (DegenerateOn G k) (degenerate_empty G k) w
  have hpoint : ∀ π : Orders V, |rankWeight G C k w π - rankWeight G C k w (σ π)| ≤
      (B - rankWeight G C k w π) + (B - rankWeight G C k w (σ π)) := by
    intro π
    have h₁ := rankWeight_le_beta G C k w π
    have h₂ := rankWeight_le_beta G C k w (σ π)
    apply abs_le.mpr
    dsimp [B]
    constructor <;> linarith
  have hs := sum_le_sum (fun π (_ : π ∈ (univ : Finset (Orders V))) => hpoint π)
  rw [sum_add_distrib] at hs
  have he : (∑ π : Orders V, (B - rankWeight G C k w (σ π))) =
      ∑ π : Orders V, (B - rankWeight G C k w π) :=
    σ.sum_comp (fun π => B - rankWeight G C k w π)
  rw [he] at hs
  change _ ≤ 2 * (Fintype.card (Orders V) : ℝ) * selectionSurplus G C k w
  have hd := rank_deficit_sum G C k w
  change (∑ π : Orders V, (B - rankWeight G C k w π)) = _ at hd
  linarith

theorem score_difference_bound (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    (r s : V → ℕ) (hr : Function.Injective r) (hs : Function.Injective s) :
    |score G C k w r - score G C k w s| ≤
      (Fintype.card (Orders V) : ℝ) * selectionSurplus G C k w := by
  classical
  obtain ⟨π, hπ⟩ := score_injective_order G C k w r hr
  obtain ⟨τ, hτ⟩ := score_injective_order G C k w s hs
  rw [hπ, hτ]
  let B := beta C (DegenerateOn G k) (degenerate_empty G k) w
  have hnonneg : ∀ ρ : Orders V, 0 ≤ B - rankWeight G C k w ρ :=
    fun ρ => sub_nonneg.mpr (rankWeight_le_beta G C k w ρ)
  have hsingle (ρ : Orders V) : B - rankWeight G C k w ρ ≤
      (Fintype.card (Orders V) : ℝ) * selectionSurplus G C k w := by
    have hh := Finset.single_le_sum (fun t (_ : t ∈ (univ : Finset (Orders V))) => hnonneg t)
      (mem_univ ρ)
    rw [rank_deficit_sum] at hh
    exact hh
  have h₁ := hsingle π
  have h₂ := hsingle τ
  have hn₁ := hnonneg π
  have hn₂ := hnonneg τ
  apply abs_le.mpr
  constructor <;> linarith

/-- Exact prefix exchange identity without an equality hypothesis.
This is the quantitative form of the equation used in A2. -/
theorem prefix_score_difference (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    {u v : V} (huC : u ∈ C) (hvC : v ∈ C) (hadj : G.Adj u v)
    (S : Finset V) (hu : u ∉ S) (hv : v ∉ S) :
    score G C k w (prefixRank S u v) - score G C k w (prefixRank S v u) =
      (if (neighbors G C u ∩ S).card = k then w u else 0) -
      (if (neighbors G C v ∩ S).card = k then w v else 0) := by
  classical
  have huv : u ≠ v := hadj.ne
  have huvT : u ∈ neighbors G C v := mem_filter.mpr ⟨huC, hadj.symm⟩
  have hvuT : v ∈ neighbors G C u := mem_filter.mpr ⟨hvC, hadj⟩
  have hsplit (f : V → ℝ) : (∑ z ∈ C, f z) =
      (∑ z ∈ (C.erase u).erase v, f z) + f v + f u := by
    have hv' : v ∈ C.erase u := mem_erase.mpr ⟨Ne.symm huv, hvC⟩
    rw [← sum_erase_add C f huC, ← sum_erase_add (C.erase u) f hv']
  unfold score
  rw [hsplit, hsplit]
  have hbulk : (∑ z ∈ (C.erase u).erase v,
      if before (neighbors G C z) (prefixRank S u v) z ≤ k then w z else 0) =
      ∑ z ∈ (C.erase u).erase v,
      if before (neighbors G C z) (prefixRank S v u) z ≤ k then w z else 0 := by
    apply sum_congr rfl
    intro z hz
    rw [before_prefix_other _ S hu hv huv (mem_erase.mp (mem_erase.mp hz).2).1 (mem_erase.mp hz).1]
  rw [hbulk, before_prefix_first _ S hu hv huv, before_prefix_second _ S hu hv huv huvT,
    before_prefix_first _ S hv hu (Ne.symm huv), before_prefix_second _ S hv hu (Ne.symm huv) hvuT]
  have h₁ := threshold_jump (neighbors G C u ∩ S).card k (w u)
  have h₂ := threshold_jump (neighbors G C v ∩ S).card k (w v)
  linarith

theorem prefix_jump_bound (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    {u v : V} (huC : u ∈ C) (hvC : v ∈ C) (hadj : G.Adj u v)
    (S : Finset V) (hu : u ∉ S) (hv : v ∉ S) :
    |(if (neighbors G C u ∩ S).card = k then w u else 0) -
      (if (neighbors G C v ∩ S).card = k then w v else 0)| ≤
      (Fintype.card (Orders V) : ℝ) * selectionSurplus G C k w := by
  rw [← prefix_score_difference G C k w huC hvC hadj S hu hv]
  exact score_difference_bound G C k w _ _ (prefixRank_injective S u v) (prefixRank_injective S v u)

theorem allocation_repair_gain {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (σ : Orders V ≃ Orders V) :
    (∑ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v)) +
      (∑ π : Orders V,
        |rankWeight G K.C k (fun v => (K.part v).card - (1 : ℝ)) π -
          rankWeight G K.C k (fun v => (K.part v).card - (1 : ℝ)) (σ π)|) /
        (2 * (Fintype.card (Orders V) : ℝ)) ≤ deficit G Δ k := by
  classical
  letI : Nonempty (Orders V) := ⟨Fintype.equivFin V⟩
  have hN : (0 : ℝ) < Fintype.card (Orders V) := by exact_mod_cast Fintype.card_pos
  have hg := repair_average_gain G K.C k (fun v => (K.part v).card - (1 : ℝ)) σ
  change _ ≤ 2 * (Fintype.card (Orders V) : ℝ) * selectionGap K k at hg
  have hd := allocation_budget K Δ k
  have hdiv : (∑ π : Orders V,
      |rankWeight G K.C k (fun v => (K.part v).card - (1 : ℝ)) π -
        rankWeight G K.C k (fun v => (K.part v).card - (1 : ℝ)) (σ π)|) /
      (2 * (Fintype.card (Orders V) : ℝ)) ≤ selectionGap K k := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (Fintype.card (Orders V) : ℝ))).mpr
    nlinarith
  linarith

end DirectionA
