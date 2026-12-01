import DirectionA.PrefixExpectation

namespace DirectionA
open Finset ForestBipartite DominationTransfer MeasureTheory
open scoped BigOperators Interval
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem extend_comparison_iff (B : Finset V) (ρ : Orders B) (x y : B) :
    (orderRank (extendRelativeOrder B ρ) x.val < orderRank (extendRelativeOrder B ρ) y.val) ↔
      orderRank ρ x < orderRank ρ y := by
  have hh := relativeOrder_lt_iff (extendRelativeOrder B ρ) B x y
  rw [relativeOrder_extend] at hh
  exact hh.symm

theorem extend_adjacent_iff (B : Finset V) (ρ : Orders B) {u v : V}
    (hu : u ∈ B) (hv : v ∈ B) :
    LocallyAdjacent B u v (extendRelativeOrder B ρ) ↔
      LocallyAdjacent univ (⟨u, hu⟩ : B) (⟨v, hv⟩ : B) ρ := by
  constructor
  · intro h z _ hzu hzv
    have hzu' : z.val ≠ u := fun he => hzu (Subtype.ext he)
    have hzv' : z.val ≠ v := fun he => hzv (Subtype.ext he)
    exact (extend_comparison_iff B ρ z ⟨u, hu⟩).symm.trans
      ((h z.val z.property hzu' hzv').trans (extend_comparison_iff B ρ z ⟨v, hv⟩))
  · intro h z hz hzu hzv
    have hzu' : (⟨z, hz⟩ : B) ≠ ⟨u, hu⟩ := fun he => hzu (congrArg Subtype.val he)
    have hzv' : (⟨z, hz⟩ : B) ≠ ⟨v, hv⟩ := fun he => hzv (congrArg Subtype.val he)
    exact (extend_comparison_iff B ρ ⟨z, hz⟩ ⟨u, hu⟩).trans
      ((h ⟨z, hz⟩ (mem_univ _) hzu' hzv').trans
        (extend_comparison_iff B ρ ⟨z, hz⟩ ⟨v, hv⟩).symm)

noncomputable def subtypePrefixCount (B T : Finset V) (S : Finset B) : ℕ := by
  classical exact (S.filter fun x => x.val ∈ T).card

theorem extend_prefix_count (B T : Finset V) (hT : T ⊆ B) (ρ : Orders B) {u v : V}
    (hu : u ∈ B) (hv : v ∈ B) :
    (T.filter fun x => orderRank (extendRelativeOrder B ρ) x <
      min (orderRank (extendRelativeOrder B ρ) u) (orderRank (extendRelativeOrder B ρ) v)).card =
      subtypePrefixCount B T (earlierPrefix ρ ⟨u, hu⟩ ⟨v, hv⟩) := by
  classical
  unfold subtypePrefixCount
  apply card_bij (fun x hx => (⟨x, hT (mem_filter.mp hx).1⟩ : B))
  · intro x hx
    have ht := (mem_filter.mp hx).1
    have hc := lt_min_iff.mp (mem_filter.mp hx).2
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_univ _, lt_min_iff.mpr ⟨?_, ?_⟩⟩, ht⟩
    · exact (extend_comparison_iff B ρ ⟨x, hT ht⟩ ⟨u, hu⟩).mp hc.1
    · exact (extend_comparison_iff B ρ ⟨x, hT ht⟩ ⟨v, hv⟩).mp hc.2
  · intro x hx y hy he
    exact congrArg Subtype.val he
  · intro y hy
    have ht := (mem_filter.mp hy).2
    have hc := lt_min_iff.mp (mem_filter.mp (mem_filter.mp hy).1).2
    have hm : y.val ∈ T.filter (fun x => orderRank (extendRelativeOrder B ρ) x <
        min (orderRank (extendRelativeOrder B ρ) u) (orderRank (extendRelativeOrder B ρ) v)) := by
      apply mem_filter.mpr
      refine ⟨ht, lt_min_iff.mpr ⟨?_, ?_⟩⟩
      · exact (extend_comparison_iff B ρ y ⟨u, hu⟩).mpr hc.1
      · exact (extend_comparison_iff B ρ y ⟨v, hv⟩).mpr hc.2
    exact ⟨y.val, hm, Subtype.ext rfl⟩

noncomputable def blockPrefixJump (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    (u v : V) (S : Finset (swapBlock G C u v)) : ℝ :=
  |(if subtypePrefixCount _ ((neighbors G C u).erase v) S = k then w u else 0) -
    (if subtypePrefixCount _ ((neighbors G C v).erase u) S = k then w v else 0)|

theorem activeEdgeJump_eq_prefixStatistic (G : SimpleGraph V) (C : Finset V) (k : ℕ)
    (w : V → ℝ) (u v : V) (ρ : Orders (swapBlock G C u v)) :
    activeEdgeJump G C k w u v (extendRelativeOrder (swapBlock G C u v) ρ) =
      adjacentPrefixStatistic (blockPrefixJump G C k w u v)
        ⟨u, mem_insert_self _ _⟩ ⟨v, mem_insert_of_mem (mem_insert_self _ _)⟩ ρ := by
  classical
  let B := swapBlock G C u v
  have hu : u ∈ B := mem_insert_self _ _
  have hv : v ∈ B := mem_insert_of_mem (mem_insert_self _ _)
  have hNu : (neighbors G C u).erase v ⊆ B := by
    intro x hx
    exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_of_mem_erase hx)))
  have hNv : (neighbors G C v).erase u ⊆ B := by
    intro x hx
    exact mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_of_mem_erase hx)))
  have h₁ := extend_prefix_count B ((neighbors G C u).erase v) hNu ρ hu hv
  have h₂ := extend_prefix_count B ((neighbors G C v).erase u) hNv ρ hv hu
  rw [earlierPrefix_comm ρ (⟨v, hv⟩ : B) ⟨u, hu⟩] at h₂
  have ha := extend_adjacent_iff B ρ hu hv
  unfold activeEdgeJump adjacentPrefixStatistic
  rw [show LocallyAdjacent (swapBlock G C u v) u v (extendRelativeOrder B ρ) =
    LocallyAdjacent univ (⟨u, hu⟩ : B) (⟨v, hv⟩ : B) ρ from propext ha]
  unfold edgeJump blockPrefixJump edgeBefore
  rw [h₁, h₂]

noncomputable def graphPrefixIntegral (G : SimpleGraph V) (C : Finset V) (k : ℕ)
    (w : V → ℝ) (u v : V) : ℝ :=
  ∫ t : ℝ in 0..1, prefixMixture (blockPrefixJump G C k w u v)
    (prefixRemainder ∅ (⟨u, mem_insert_self _ _⟩ : swapBlock G C u v)
      ⟨v, mem_insert_of_mem (mem_insert_self _ _)⟩) t

/-- Actual local graph-order gain, rather than an abstract integral model. -/
theorem local_graph_gain_eq_integral (G : SimpleGraph V) (C : Finset V) (k : ℕ)
    (w : V → ℝ) {u v : V} (huv : u ≠ v) :
    (∑ ρ : Orders (swapBlock G C u v),
      activeEdgeJump G C k w u v (extendRelativeOrder (swapBlock G C u v) ρ)) /
      (Fintype.card (Orders (swapBlock G C u v)) : ℝ) =
      (2 / ((swapBlock G C u v).card : ℝ)) * graphPrefixIntegral G C k w u v := by
  classical
  rw [sum_congr rfl (fun ρ _ => activeEdgeJump_eq_prefixStatistic G C k w u v ρ)]
  have hne : (⟨u, mem_insert_self _ _⟩ : swapBlock G C u v) ≠
      ⟨v, mem_insert_of_mem (mem_insert_self _ _)⟩ := fun he => huv (congrArg Subtype.val he)
  have hh := adjacentPrefixAverage_eq_integral (blockPrefixJump G C k w u v) hne
  simpa only [adjacentPrefixAverage, graphPrefixIntegral, Fintype.card_coe] using hh

/-- The exact graph-prefix integral is paid by the actual selection surplus. -/
theorem graph_integral_gain_bound (G : SimpleGraph V) (C : Finset V) (k : ℕ)
    (w : V → ℝ) {u v : V} (huC : u ∈ C) (hvC : v ∈ C) (hAdj : G.Adj u v) :
    graphPrefixIntegral G C k w u v / ((swapBlock G C u v).card : ℝ) ≤
      selectionSurplus G C k w := by
  classical
  let B := swapBlock G C u v
  letI : Nonempty (Orders B) := ⟨Fintype.equivFin B⟩
  have hM : (0 : ℝ) < Fintype.card (Orders B) := by exact_mod_cast Fintype.card_pos
  have hg := local_relative_jump_bound G C k w huC hvC hAdj
  have hd : (∑ ρ : Orders B,
      activeEdgeJump G C k w u v (extendRelativeOrder B ρ)) /
      (Fintype.card (Orders B) : ℝ) ≤ 2 * selectionSurplus G C k w := by
    apply (div_le_iff₀ hM).mpr
    nlinarith
  rw [local_graph_gain_eq_integral G C k w (fun he => hAdj.ne he)] at hd
  have he : (2 / ((swapBlock G C u v).card : ℝ)) * graphPrefixIntegral G C k w u v =
      2 * (graphPrefixIntegral G C k w u v / ((swapBlock G C u v).card : ℝ)) := by ring
  rw [he] at hd
  linarith

/-- The integral gain combines with the local-loss budget in the actual graph deficit. -/
theorem allocation_graph_integral_gain {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    {u v : V} (huC : u ∈ K.C) (hvC : v ∈ K.C) (hAdj : G.Adj u v) :
    (∑ c ∈ K.C, localLoss Δ k (K.part c).card (degreeIn G K.C c)) +
      graphPrefixIntegral G K.C k (fun c => (K.part c).card - (1 : ℝ)) u v /
        ((swapBlock G K.C u v).card : ℝ) ≤ deficit G Δ k := by
  have hg := graph_integral_gain_bound G K.C k (fun c => (K.part c).card - (1 : ℝ))
    huC hvC hAdj
  change _ ≤ selectionGap K k at hg
  have hb := allocation_budget K Δ k
  linarith

end DirectionA
