import DirectionA.QuantitativeExchange

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def swapOrder (u v : V) (π : Orders V) : Orders V := by
  classical exact (Equiv.swap u v).trans π

theorem swapOrder_rank (u v : V) (π : Orders V) (x : V) :
    orderRank (swapOrder u v π) x = orderRank π (Equiv.swap u v x) := rfl

theorem swapOrder_involutive (u v : V) : Function.Involutive (swapOrder u v) := by
  classical
  intro π
  ext x
  simp [swapOrder]

/-- u and v are adjacent in the relative order on B. Vertices outside B
may lie between them in the full order. -/
def LocallyAdjacent (B : Finset V) (u v : V) (π : Orders V) : Prop :=
  ∀ z ∈ B, z ≠ u → z ≠ v →
    (orderRank π z < orderRank π u ↔ orderRank π z < orderRank π v)

theorem locallyAdjacent_symm (B : Finset V) (u v : V) (π : Orders V) :
    LocallyAdjacent B u v π ↔ LocallyAdjacent B v u π := by
  constructor <;> intro h z hz hzu hzv <;> exact (h z hz hzv hzu).symm

theorem locallyAdjacent_swap_iff (B : Finset V) (u v : V) (π : Orders V) :
    LocallyAdjacent B u v (swapOrder u v π) ↔ LocallyAdjacent B u v π := by
  classical
  constructor <;> intro h z hz hzu hzv
  · have hh := h z hz hzu hzv
    simpa only [swapOrder_rank, Equiv.swap_apply_of_ne_of_ne hzu hzv,
      Equiv.swap_apply_left, Equiv.swap_apply_right] using hh.symm
  · have hh := h z hz hzu hzv
    simpa only [swapOrder_rank, Equiv.swap_apply_of_ne_of_ne hzu hzv,
      Equiv.swap_apply_left, Equiv.swap_apply_right] using hh.symm

noncomputable def localSwap (B : Finset V) (u v : V) (π : Orders V) : Orders V := by
  classical exact if LocallyAdjacent B u v π then swapOrder u v π else π

theorem localSwap_involutive (B : Finset V) (u v : V) : Function.Involutive (localSwap B u v) := by
  classical
  intro π
  by_cases h : LocallyAdjacent B u v π
  · have h' := (locallyAdjacent_swap_iff B u v π).mpr h
    simp only [localSwap, ite_eq_left h, ite_eq_left h']
    exact swapOrder_involutive u v π
  · simp only [localSwap, ite_eq_right h]

noncomputable def localSwapEquiv (B : Finset V) (u v : V) : Orders V ≃ Orders V :=
  { toFun := localSwap B u v
    invFun := localSwap B u v
    left_inv := localSwap_involutive B u v
    right_inv := localSwap_involutive B u v }

theorem localSwapEquiv_apply (B : Finset V) (u v : V) (π : Orders V) :
    localSwapEquiv B u v π = localSwap B u v π := rfl

theorem localSwap_preserves_sum (B : Finset V) (u v : V) (f : Orders V → ℝ) :
    (∑ π : Orders V, f (localSwap B u v π)) = ∑ π : Orders V, f π :=
  (localSwapEquiv B u v).sum_comp f

theorem localSwap_average_gain (G : SimpleGraph V) (C B : Finset V) (k : ℕ)
    (w : V → ℝ) (u v : V) :
    (∑ π : Orders V, |rankWeight G C k w π - rankWeight G C k w (localSwap B u v π)|) ≤
      2 * (Fintype.card (Orders V) : ℝ) * selectionSurplus G C k w :=
  repair_average_gain G C k w (localSwapEquiv B u v)

noncomputable def swapBlock (G : SimpleGraph V) (C : Finset V) (u v : V) : Finset V :=
  insert u (insert v (neighbors G C u ∪ neighbors G C v))

private theorem reverse_comparison {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c)
    (h : a < b ↔ a < c) : b < a ↔ c < a := by
  omega

/-- A swap leaves another vertex's predecessor count fixed whenever its
neighbours are outside the pair, or the pair is locally adjacent around it. -/
theorem before_swap_other (T : Finset V) (π : Orders V) {u v z : V}
    (hzu : z ≠ u) (hzv : z ≠ v)
    (hlocal : u ∈ T ∨ v ∈ T →
      (orderRank π z < orderRank π u ↔ orderRank π z < orderRank π v)) :
    before T (orderRank (swapOrder u v π)) z = before T (orderRank π) z := by
  classical
  have hrz : orderRank (swapOrder u v π) z = orderRank π z := by
    rw [swapOrder_rank, Equiv.swap_apply_of_ne_of_ne hzu hzv]
  have hzru : orderRank π z ≠ orderRank π u := fun he => hzu (orderRank_injective π he)
  have hzrv : orderRank π z ≠ orderRank π v := fun he => hzv (orderRank_injective π he)
  unfold before
  congr 1
  ext x
  simp only [mem_filter, hrz]
  by_cases hx : x ∈ T
  · simp only [hx, true_and]
    by_cases hxu : x = u
    · subst x
      rw [swapOrder_rank, Equiv.swap_apply_left]
      exact (reverse_comparison hzru hzrv (hlocal (Or.inl hx))).symm
    · by_cases hxv : x = v
      · subst x
        rw [swapOrder_rank, Equiv.swap_apply_right]
        exact reverse_comparison hzru hzrv (hlocal (Or.inr hx))
      · rw [swapOrder_rank, Equiv.swap_apply_of_ne_of_ne hxu hxv]
  · simp only [hx, false_and]

theorem graph_before_swap_other (G : SimpleGraph V) (C : Finset V) (π : Orders V)
    {u v z : V} (hz : z ∈ C) (hzu : z ≠ u) (hzv : z ≠ v)
    (hlocal : LocallyAdjacent (swapBlock G C u v) u v π) :
    before (neighbors G C z) (orderRank (swapOrder u v π)) z =
      before (neighbors G C z) (orderRank π) z := by
  classical
  apply before_swap_other _ π hzu hzv
  intro hn
  have hzB : z ∈ swapBlock G C u v := by
    apply mem_insert_of_mem
    apply mem_insert_of_mem
    rcases hn with hn | hn
    · exact mem_union_left _ (mem_filter.mpr ⟨hz, (mem_filter.mp hn).2.symm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hz, (mem_filter.mp hn).2.symm⟩)
  exact hlocal z hzB hzu hzv

end DirectionA
