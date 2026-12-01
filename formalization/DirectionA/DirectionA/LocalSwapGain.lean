import DirectionA.LocalSwap

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem before_split_vertex (T : Finset V) (r : V → ℕ) (z : V) {a : V} (ha : a ∈ T) :
    before T r z = before (T.erase a) r z + if r a < r z then 1 else 0 := by
  classical
  unfold before
  rw [filter_erase]
  by_cases h : r a < r z
  · rw [if_pos h, card_erase_of_mem (mem_filter.mpr ⟨ha, h⟩)]
    have hh : 0 < (T.filter (fun x => r x < r z)).card := card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, h⟩⟩
    omega
  · rw [if_neg h, erase_eq_of_notMem (by simp [h]), add_zero]

theorem before_local_pair (T B : Finset V) (π : Orders V) {u v : V}
    (hT : T ⊆ B) (hu : u ∉ T) (hv : v ∉ T) (hl : LocallyAdjacent B u v π) :
    before T (orderRank π) u = before T (orderRank π) v := by
  classical
  unfold before
  congr 1
  ext x
  simp only [mem_filter]
  by_cases hx : x ∈ T
  · simp only [hx, true_and]
    exact hl x (hT hx) (by intro he; exact hu (he ▸ hx)) (by intro he; exact hv (he ▸ hx))
  · simp only [hx, false_and]

theorem before_swap_pair_left (T : Finset V) (π : Orders V) {u v : V}
    (hu : u ∉ T) (hv : v ∉ T) :
    before T (orderRank (swapOrder u v π)) u = before T (orderRank π) v := by
  classical
  unfold before
  congr 1
  ext x
  simp only [mem_filter]
  by_cases hx : x ∈ T
  · have hxu : x ≠ u := by intro he; exact hu (he ▸ hx)
    have hxv : x ≠ v := by intro he; exact hv (he ▸ hx)
    simp only [hx, true_and, swapOrder_rank, Equiv.swap_apply_of_ne_of_ne hxu hxv,
      Equiv.swap_apply_left]
  · simp only [hx, false_and]

theorem before_swap_pair_right (T : Finset V) (π : Orders V) {u v : V}
    (hu : u ∉ T) (hv : v ∉ T) :
    before T (orderRank (swapOrder u v π)) v = before T (orderRank π) u := by
  classical
  unfold before
  congr 1
  ext x
  simp only [mem_filter]
  by_cases hx : x ∈ T
  · have hxu : x ≠ u := by intro he; exact hu (he ▸ hx)
    have hxv : x ≠ v := by intro he; exact hv (he ▸ hx)
    simp only [hx, true_and, swapOrder_rank, Equiv.swap_apply_of_ne_of_ne hxu hxv,
      Equiv.swap_apply_right]
  · simp only [hx, false_and]

noncomputable def edgeBefore (G : SimpleGraph V) (C : Finset V) (π : Orders V) (u v : V) : ℕ := by
  classical exact ((neighbors G C u).erase v |>.filter fun x =>
    orderRank π x < min (orderRank π u) (orderRank π v)).card

noncomputable def edgeJump (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    (u v : V) (π : Orders V) : ℝ := by
  classical exact (if edgeBefore G C π u v = k then w u else 0) -
    (if edgeBefore G C π v u = k then w v else 0)

theorem edgeJump_reverse (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    (u v : V) (π : Orders V) : edgeJump G C k w v u π = -edgeJump G C k w u v π := by
  unfold edgeJump
  ring

theorem swapBlock_comm (G : SimpleGraph V) (C : Finset V) (u v : V) :
    swapBlock G C u v = swapBlock G C v u := by
  classical
  simp only [swapBlock, union_comm, insert_comm]

theorem swapOrder_comm (u v : V) (π : Orders V) : swapOrder u v π = swapOrder v u π := by
  classical
  simp only [swapOrder, Equiv.swap_comm]

/-- The exact weight difference for a locally adjacent pair in increasing
order, including all other graph vertices in the score calculation. -/
theorem locally_adjacent_score_difference (G : SimpleGraph V) (C : Finset V) (k : ℕ)
    (w : V → ℝ) (π : Orders V) {u v : V} (huC : u ∈ C) (hvC : v ∈ C)
    (hAdj : G.Adj u v) (hlocal : LocallyAdjacent (swapBlock G C u v) u v π)
    (horder : orderRank π u < orderRank π v) :
    rankWeight G C k w π - rankWeight G C k w (swapOrder u v π) = edgeJump G C k w u v π := by
  classical
  let Tu := (neighbors G C u).erase v
  let Tv := (neighbors G C v).erase u
  have huN : u ∈ neighbors G C v := mem_filter.mpr ⟨huC, hAdj.symm⟩
  have hvN : v ∈ neighbors G C u := mem_filter.mpr ⟨hvC, hAdj⟩
  have hTuU : u ∉ Tu := by
    intro hx
    exact (mem_filter.mp (mem_erase.mp hx).2).2.ne rfl
  have hTuV : v ∉ Tu := notMem_erase _ _
  have hTvU : u ∉ Tv := notMem_erase _ _
  have hTvV : v ∉ Tv := by
    intro hx
    exact (mem_filter.mp (mem_erase.mp hx).2).2.ne rfl
  have hTuB : Tu ⊆ swapBlock G C u v := by
    intro x hx
    exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_erase.mp hx).2))
  have hTvB : Tv ⊆ swapBlock G C u v := by
    intro x hx
    exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_erase.mp hx).2))
  have hEu := before_local_pair Tu _ π hTuB hTuU hTuV hlocal
  have hEv := before_local_pair Tv _ π hTvB hTvU hTvV hlocal
  have h₁ : before (neighbors G C u) (orderRank π) u = before Tu (orderRank π) u := by
    rw [before_split_vertex _ _ _ hvN]
    simp [Tu, Nat.not_lt_of_gt horder]
  have h₂ : before (neighbors G C v) (orderRank π) v = before Tv (orderRank π) u + 1 := by
    rw [before_split_vertex _ _ _ huN]
    rw [← hEv]
    simp only [ite_eq_left horder]
  have h₃ : before (neighbors G C u) (orderRank (swapOrder u v π)) u = before Tu (orderRank π) u + 1 := by
    rw [before_split_vertex _ _ _ hvN, before_swap_pair_left _ π hTuU hTuV, ← hEu]
    simp only [swapOrder_rank, Equiv.swap_apply_left, Equiv.swap_apply_right, ite_eq_left horder]
  have h₄ : before (neighbors G C v) (orderRank (swapOrder u v π)) v = before Tv (orderRank π) u := by
    rw [before_split_vertex _ _ _ huN, before_swap_pair_right _ π hTvU hTvV]
    simp only [swapOrder_rank, Equiv.swap_apply_left, Equiv.swap_apply_right,
      ite_eq_right (Nat.not_lt_of_gt horder), add_zero]
  have hsplit (f : V → ℝ) : (∑ z ∈ C, f z) =
      (∑ z ∈ (C.erase u).erase v, f z) + f v + f u := by
    have hv' : v ∈ C.erase u := mem_erase.mpr ⟨Ne.symm hAdj.ne, hvC⟩
    rw [← sum_erase_add C f huC, ← sum_erase_add (C.erase u) f hv']
  rw [← score_order, ← score_order]
  unfold score
  rw [hsplit, hsplit]
  have hbulk : (∑ z ∈ (C.erase u).erase v,
      if before (neighbors G C z) (orderRank (swapOrder u v π)) z ≤ k then w z else 0) =
      ∑ z ∈ (C.erase u).erase v,
      if before (neighbors G C z) (orderRank π) z ≤ k then w z else 0 := by
    apply sum_congr rfl
    intro z hz
    have hzC := mem_of_mem_erase (mem_of_mem_erase hz)
    rw [graph_before_swap_other G C π hzC (mem_erase.mp (mem_erase.mp hz).2).1
      (mem_erase.mp hz).1 hlocal]
  rw [hbulk, h₁, h₂, h₃, h₄]
  have hJu : edgeBefore G C π u v = before Tu (orderRank π) u := by
    simp only [edgeBefore, min_eq_left horder.le, before, Tu]
  have hJv : edgeBefore G C π v u = before Tv (orderRank π) u := by
    simp only [edgeBefore, min_eq_right horder.le, before, Tv]
  unfold edgeJump
  rw [hJu, hJv]
  have hAu := threshold_jump (before Tu (orderRank π) u) k (w u)
  have hAv := threshold_jump (before Tv (orderRank π) u) k (w v)
  linarith

noncomputable def activeEdgeJump (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    (u v : V) (π : Orders V) : ℝ := by
  classical exact if LocallyAdjacent (swapBlock G C u v) u v π then |edgeJump G C k w u v π| else 0

theorem localSwap_absolute_difference (G : SimpleGraph V) (C : Finset V) (k : ℕ)
    (w : V → ℝ) (π : Orders V) {u v : V} (huC : u ∈ C) (hvC : v ∈ C) (hAdj : G.Adj u v) :
    |rankWeight G C k w π - rankWeight G C k w (localSwap (swapBlock G C u v) u v π)| =
      activeEdgeJump G C k w u v π := by
  classical
  unfold activeEdgeJump
  by_cases hlocal : LocallyAdjacent (swapBlock G C u v) u v π
  · rw [localSwap, ite_eq_left hlocal, ite_eq_left hlocal]
    by_cases horder : orderRank π u < orderRank π v
    · rw [locally_adjacent_score_difference G C k w π huC hvC hAdj hlocal horder]
    · have he : orderRank π u ≠ orderRank π v := fun h => hAdj.ne (orderRank_injective π h)
      have hrev : orderRank π v < orderRank π u := by omega
      have hlrev : LocallyAdjacent (swapBlock G C v u) v u π := by
        rw [swapBlock_comm G C v u]
        exact (locallyAdjacent_symm _ u v π).mp hlocal
      have hh := locally_adjacent_score_difference G C k w π hvC huC hAdj.symm hlrev hrev
      rw [swapOrder_comm v u π, edgeJump_reverse] at hh
      rw [hh, abs_neg]
  · simp only [localSwap, ite_eq_right hlocal, sub_self, abs_zero]

theorem actual_local_jump_bound (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    {u v : V} (huC : u ∈ C) (hvC : v ∈ C) (hAdj : G.Adj u v) :
    (∑ π : Orders V, activeEdgeJump G C k w u v π) ≤
        2 * (Fintype.card (Orders V) : ℝ) * selectionSurplus G C k w := by
  classical
  have hg := localSwap_average_gain G C (swapBlock G C u v) k w u v
  simpa only [localSwap_absolute_difference G C k w _ huC hvC hAdj] using hg

end DirectionA
