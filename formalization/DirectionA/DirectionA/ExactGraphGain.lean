import DirectionA.ExactThresholdIntegral
import DirectionA.MultiBlockBudget

namespace DirectionA
open Finset ForestBipartite DominationTransfer MeasureTheory
open scoped BigOperators Interval
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem blockNeighborSet_inter (X D E : Finset V) :
    blockNeighborSet X D ∩ blockNeighborSet X E = blockNeighborSet X (D ∩ E) := by
  ext x
  simp [mem_blockNeighborSet]

theorem blockNeighborSet_sdiff (X D E : Finset V) :
    blockNeighborSet X D \ blockNeighborSet X E = blockNeighborSet X (D \ E) := by
  ext x
  simp [mem_blockNeighborSet]

/-- The actual graph-prefix integral has the exact two-threshold formula.
No new random distribution or numerical event certificate is assumed. -/
theorem graph_prefix_integral_exact (G : SimpleGraph V) (C : Finset V) (k : ℕ)
    (w : V → ℝ) {u v : V} (huC : u ∈ C) (hvC : v ∈ C) (hAdj : G.Adj u v)
    (hwu : 0 ≤ w u) (hwv : 0 ≤ w v)
    (hku : k < degreeIn G C u) (hkv : k < degreeIn G C v) :
    graphPrefixIntegral G C k w u v =
      w u / (degreeIn G C u : ℝ) + w v / (degreeIn G C v : ℝ) -
        2 * min (w u) (w v) * jointPatternProbability
          (((neighbors G C u).erase v) ∩ ((neighbors G C v).erase u)).card
          (((neighbors G C u).erase v) \ ((neighbors G C v).erase u)).card
          (((neighbors G C v).erase u) \ ((neighbors G C u).erase v)).card k := by
  classical
  let X := swapBlock G C u v
  let D := (neighbors G C u).erase v
  let E := (neighbors G C v).erase u
  let A := blockNeighborSet X D
  let B := blockNeighborSet X E
  let T := prefixRemainder ∅ (⟨u, mem_insert_self _ _⟩ : X) ⟨v, mem_insert_of_mem (mem_insert_self _ _)⟩
  have hDX : D ⊆ X := by
    intro x hx
    exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_of_mem_erase hx)))
  have hEX : E ⊆ X := by
    intro x hx
    exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_of_mem_erase hx)))
  have huD : u ∉ D := by intro hh; exact (mem_filter.mp (mem_of_mem_erase hh)).2.ne rfl
  have hvE : v ∉ E := by intro hh; exact (mem_filter.mp (mem_of_mem_erase hh)).2.ne rfl
  have hAT : A ⊆ T := blockNeighborSet_subset_remainder X D (mem_insert_self _ _)
    (mem_insert_of_mem (mem_insert_self _ _)) huD (notMem_erase v _)
  have hBT : B ⊆ T := blockNeighborSet_subset_remainder X E (mem_insert_self _ _)
    (mem_insert_of_mem (mem_insert_self _ _)) (notMem_erase u _) hvE
  have hAc : A.card + 1 = degreeIn G C u := by
    rw [show A.card = D.card from blockNeighborSet_card X D hDX]
    exact card_erase_add_one (mem_filter.mpr ⟨hvC, hAdj⟩)
  have hBc : B.card + 1 = degreeIn G C v := by
    rw [show B.card = E.card from blockNeighborSet_card X E hEX]
    exact card_erase_add_one (mem_filter.mpr ⟨huC, hAdj.symm⟩)
  have hC : (A ∩ B).card = (D ∩ E).card := by
    rw [show A ∩ B = blockNeighborSet X (D ∩ E) from blockNeighborSet_inter X D E]
    exact blockNeighborSet_card X _ (inter_subset_left.trans hDX)
  have hU : (A \ B).card = (D \ E).card := by
    rw [show A \ B = blockNeighborSet X (D \ E) from blockNeighborSet_sdiff X D E]
    exact blockNeighborSet_card X _ (sdiff_subset.trans hDX)
  have hW : (B \ A).card = (E \ D).card := by
    rw [show B \ A = blockNeighborSet X (E \ D) from blockNeighborSet_sdiff X E D]
    exact blockNeighborSet_card X _ (sdiff_subset.trans hEX)
  have hf : blockPrefixJump G C k w u v = (fun S => |thresholdDifference A B k (w u) (w v) S|) := by
    funext S
    exact blockPrefixJump_eq_threshold G C k w u v S
  have he := threshold_integral_exact_over T A B hAT hBT k (w u) (w v) hwu hwv (by omega) (by omega)
  change (∫ t : ℝ in 0..1, prefixMixture (blockPrefixJump G C k w u v) T t) = _
  rw [hf, he, hC, hU, hW]
  have hAcR : (A.card : ℝ) + 1 = (degreeIn G C u : ℝ) := by exact_mod_cast hAc
  have hBcR : (B.card : ℝ) + 1 = (degreeIn G C v : ℝ) := by exact_mod_cast hBc
  rw [hAcR, hBcR]

/-- The normalized exact formula is the actual mean positive repair gain.
The factor 1/2 from choosing the better order is already accounted for. -/
theorem actual_repair_average_exact (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    {u v : V} (huC : u ∈ C) (hvC : v ∈ C) (hAdj : G.Adj u v)
    (hwu : 0 ≤ w u) (hwv : 0 ≤ w v)
    (hku : k < degreeIn G C u) (hkv : k < degreeIn G C v) :
    (∑ π : Orders V, repairGain (rankWeight G C k w) (localSwap (swapBlock G C u v) u v) π) /
        (Fintype.card (Orders V) : ℝ) =
      (w u / (degreeIn G C u : ℝ) + w v / (degreeIn G C v : ℝ) -
        2 * min (w u) (w v) * jointPatternProbability
          (((neighbors G C u).erase v) ∩ ((neighbors G C v).erase u)).card
          (((neighbors G C u).erase v) \ ((neighbors G C v).erase u)).card
          (((neighbors G C v).erase u) \ ((neighbors G C u).erase v)).card k) /
        ((swapBlock G C u v).card : ℝ) := by
  rw [local_repairGain_sum G C k w huC hvC hAdj]
  letI : Nonempty (Orders V) := ⟨Fintype.equivFin V⟩
  have hn : (Fintype.card (Orders V) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_div_cancel_left₀ _ hn, graph_prefix_integral_exact G C k w huC hvC hAdj hwu hwv hku hkv]

end DirectionA
