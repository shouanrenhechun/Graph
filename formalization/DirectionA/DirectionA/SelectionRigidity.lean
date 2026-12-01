import DirectionA.Budget

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def rankSelection (G : SimpleGraph V) (C : Finset V) (k : ℕ)
    (π : Orders V) : Finset V := by
  classical exact C.filter fun v => before (closedWithin G C v) (orderRank π) v < k + 1

noncomputable def rankWeight (G : SimpleGraph V) (C : Finset V) (k : ℕ)
    (w : V → ℝ) (π : Orders V) : ℝ := ∑ v ∈ rankSelection G C k π, w v

theorem rankSelection_degenerate (G : SimpleGraph V) (C : Finset V) (k : ℕ) (π : Orders V) :
    DegenerateOn G k (rankSelection G C k π) := by
  classical
  apply ordered_degenerate (orderRank_injective π)
  intro v hv
  have hb := (mem_filter.mp hv).2
  rw [before_closedWithin] at hb
  have hsub : (neighbors G (rankSelection G C k π) v).filter
      (fun u => orderRank π u < orderRank π v) ⊆
      (neighbors G C v).filter (fun u => orderRank π u < orderRank π v) := by
    intro u hu
    obtain ⟨huF, hvu⟩ := mem_filter.mp (mem_filter.mp hu).1
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp huF).1, hvu⟩, (mem_filter.mp hu).2⟩
  have hle : ((neighbors G C v).filter (fun u => orderRank π u < orderRank π v)).card ≤ k := by
    change before (neighbors G C v) (orderRank π) v ≤ k
    omega
  exact (card_le_card hsub).trans hle

theorem rankWeight_sum (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ) :
    (∑ π : Orders V, rankWeight G C k w π) =
      (Fintype.card (Orders V) : ℝ) *
        ∑ v ∈ C, w v * selectionProbability k (degreeIn G C v) := by
  classical
  calc
    (∑ π : Orders V, rankWeight G C k w π) = ∑ v ∈ C, ∑ π : Orders V,
        if before (closedWithin G C v) (orderRank π) v < k + 1 then w v else 0 := by
      simp only [rankWeight, rankSelection, sum_filter]
      rw [sum_comm]
    _ = ∑ v ∈ C, w v * rankHits (closedWithin G C v) (k + 1) v := by
      apply sum_congr rfl
      intro v hv
      unfold rankHits
      rw [mul_sum]
      apply sum_congr rfl
      intro π hπ
      split_ifs <;> ring
    _ = _ := by
      simp_rw [rankHits_closedWithin]
      rw [mul_sum]
      apply sum_congr rfl
      intro v hv
      ring

/-- The first rigidity step of A2.3.3: equality of the actual beta bound
forces every permutation selection to have exactly the same weight. -/
theorem every_order_tight (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    (heq : beta C (DegenerateOn G k) (degenerate_empty G k) w =
      ∑ v ∈ C, w v * selectionProbability k (degreeIn G C v)) :
    ∀ π : Orders V, rankWeight G C k w π =
      ∑ v ∈ C, w v * selectionProbability k (degreeIn G C v) := by
  classical
  let B := beta C (DegenerateOn G k) (degenerate_empty G k) w
  have hupper : ∀ π : Orders V, rankWeight G C k w π ≤ B := by
    intro π
    have hmem : rankSelection G C k π ∈ feasibleSelections C (DegenerateOn G k) := by
      simp only [feasibleSelections, mem_filter, mem_powerset]
      exact ⟨filter_subset _ _, rankSelection_degenerate G C k π⟩
    exact Finset.le_sup' (fun F : Finset V => ∑ v ∈ F, w v) hmem
  have hsum : (∑ π : Orders V, (B - rankWeight G C k w π)) = 0 := by
    rw [sum_sub_distrib, rankWeight_sum]
    simp only [sum_const, card_univ, nsmul_eq_mul]
    dsimp [B]
    rw [heq]
    ring
  have hzero := (sum_eq_zero_iff_of_nonneg
    (fun π (_ : π ∈ (univ : Finset (Orders V))) => sub_nonneg.mpr (hupper π))).mp hsum
  intro π
  have hz := hzero π (mem_univ π)
  change B = _ at heq
  linarith

theorem equality_all_orders {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hΔ : MaxDegreeLE G Δ) (heq : deficit G Δ k = 0) :
    ∀ π : Orders V, rankWeight G K.C k (fun v => (K.part v).card - (1 : ℝ)) π =
      allocationMean K k := by
  have hg := (equality_budget_rigidity K Δ k hΔ heq).1
  have hbeta : allocationBeta K k = allocationMean K k := sub_eq_zero.mp hg
  exact every_order_tight G K.C k _ hbeta

end DirectionA
