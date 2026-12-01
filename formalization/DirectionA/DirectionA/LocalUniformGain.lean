import DirectionA.RelativeOrders

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem relative_comparison_congr (B : Finset V) (π τ : Orders V)
    (he : relativeOrder π B = relativeOrder τ B) {x y : V} (hx : x ∈ B) (hy : y ∈ B) :
    (orderRank π x < orderRank π y) ↔ (orderRank τ x < orderRank τ y) := by
  have h₁ := relativeOrder_lt_iff π B ⟨x, hx⟩ ⟨y, hy⟩
  have h₂ := relativeOrder_lt_iff τ B ⟨x, hx⟩ ⟨y, hy⟩
  rw [he] at h₁
  exact h₁.symm.trans h₂

theorem locallyAdjacent_congr (B : Finset V) (π τ : Orders V) {u v : V}
    (hu : u ∈ B) (hv : v ∈ B) (he : relativeOrder π B = relativeOrder τ B) :
    LocallyAdjacent B u v π ↔ LocallyAdjacent B u v τ := by
  constructor
  · intro h z hz hzu hzv
    exact (relative_comparison_congr B π τ he hz hu).symm.trans
      ((h z hz hzu hzv).trans (relative_comparison_congr B π τ he hz hv))
  · intro h z hz hzu hzv
    exact (relative_comparison_congr B π τ he hz hu).trans
      ((h z hz hzu hzv).trans (relative_comparison_congr B π τ he hz hv).symm)

theorem edgeBefore_congr (G : SimpleGraph V) (C B : Finset V) (π τ : Orders V) {u v : V}
    (hu : u ∈ B) (hv : v ∈ B) (hN : neighbors G C u ⊆ B)
    (he : relativeOrder π B = relativeOrder τ B) : edgeBefore G C π u v = edgeBefore G C τ u v := by
  classical
  unfold edgeBefore
  congr 1
  ext x
  simp only [mem_filter, mem_erase, lt_min_iff]
  by_cases hx : x ∈ neighbors G C u
  · rw [relative_comparison_congr B π τ he (hN hx) hu,
      relative_comparison_congr B π τ he (hN hx) hv]
  · simp only [hx, and_false, false_and]

/-- The actual graph-order jump depends only on the relative order of
the two endpoints and their core neighbours. -/
theorem activeEdgeJump_local (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    (u v : V) (π τ : Orders V)
    (he : relativeOrder π (swapBlock G C u v) = relativeOrder τ (swapBlock G C u v)) :
    activeEdgeJump G C k w u v π = activeEdgeJump G C k w u v τ := by
  classical
  let B := swapBlock G C u v
  have hu : u ∈ B := mem_insert_self _ _
  have hv : v ∈ B := mem_insert_of_mem (mem_insert_self _ _)
  have hNu : neighbors G C u ⊆ B := by
    intro x hx
    exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ hx))
  have hNv : neighbors G C v ⊆ B := by
    intro x hx
    exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ hx))
  have hAdj := locallyAdjacent_congr B π τ hu hv he
  have hJump : edgeJump G C k w u v π = edgeJump G C k w u v τ := by
    unfold edgeJump
    rw [edgeBefore_congr G C B π τ hu hv hNu he, edgeBefore_congr G C B π τ hv hu hNv he]
  unfold activeEdgeJump
  rw [show LocallyAdjacent (swapBlock G C u v) u v π =
      LocallyAdjacent (swapBlock G C u v) u v τ from propext hAdj, hJump]

theorem local_jump_uniform_sum (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    (u v : V) :
    (Fintype.card (Orders (swapBlock G C u v)) : ℝ) *
      (∑ π : Orders V, activeEdgeJump G C k w u v π) =
    (Fintype.card (Orders V) : ℝ) *
      ∑ ρ : Orders (swapBlock G C u v),
        activeEdgeJump G C k w u v (extendRelativeOrder (swapBlock G C u v) ρ) :=
  local_statistic_uniform_sum (swapBlock G C u v) (activeEdgeJump G C k w u v)
    (fun π τ he => activeEdgeJump_local G C k w u v π τ he)

/-- The full-graph factorial cancels: the true swap gain is controlled
by the average over local relative orders only. -/
theorem local_relative_jump_bound (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    {u v : V} (huC : u ∈ C) (hvC : v ∈ C) (hAdj : G.Adj u v) :
    (∑ ρ : Orders (swapBlock G C u v),
      activeEdgeJump G C k w u v (extendRelativeOrder (swapBlock G C u v) ρ)) ≤
        2 * (Fintype.card (Orders (swapBlock G C u v)) : ℝ) * selectionSurplus G C k w := by
  classical
  letI : Nonempty (Orders V) := ⟨Fintype.equivFin V⟩
  have hN : (0 : ℝ) < Fintype.card (Orders V) := by exact_mod_cast Fintype.card_pos
  have hg := actual_local_jump_bound G C k w huC hvC hAdj
  have hm := mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ)
    (Fintype.card (Orders (swapBlock G C u v))))
  rw [local_jump_uniform_sum] at hm
  apply (mul_le_mul_iff_left₀ hN).mp
  nlinarith

theorem allocation_local_relative_gain {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    {u v : V} (huC : u ∈ K.C) (hvC : v ∈ K.C) (hAdj : G.Adj u v) :
    (∑ c ∈ K.C, localLoss Δ k (K.part c).card (degreeIn G K.C c)) +
      (∑ ρ : Orders (swapBlock G K.C u v), activeEdgeJump G K.C k
        (fun c => (K.part c).card - (1 : ℝ)) u v
        (extendRelativeOrder (swapBlock G K.C u v) ρ)) /
      (2 * (Fintype.card (Orders (swapBlock G K.C u v)) : ℝ)) ≤ deficit G Δ k := by
  classical
  let B := swapBlock G K.C u v
  letI : Nonempty (Orders B) := ⟨Fintype.equivFin B⟩
  have hM : (0 : ℝ) < Fintype.card (Orders B) := by exact_mod_cast Fintype.card_pos
  have hg := local_relative_jump_bound G K.C k (fun c => (K.part c).card - (1 : ℝ)) huC hvC hAdj
  change _ ≤ 2 * (Fintype.card (Orders B) : ℝ) * selectionGap K k at hg
  have hdiv : (∑ ρ : Orders B, activeEdgeJump G K.C k
      (fun c => (K.part c).card - (1 : ℝ)) u v (extendRelativeOrder B ρ)) /
      (2 * (Fintype.card (Orders B) : ℝ)) ≤ selectionGap K k := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * (Fintype.card (Orders B) : ℝ))).mpr
    nlinarith
  have hd := allocation_budget K Δ k
  linarith

end DirectionA
