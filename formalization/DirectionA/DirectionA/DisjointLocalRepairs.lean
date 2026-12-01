import DirectionA.IndependentRepairs
import DirectionA.PolynomialDefectMargin

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def signedLocalJump (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    (u v : V) (π : Orders V) : ℝ := by
  classical exact if LocallyAdjacent (swapBlock G C u v) u v π then
    if orderRank π u < orderRank π v then edgeJump G C k w u v π else -edgeJump G C k w u v π
    else 0

theorem localSwap_signed_jump (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) (hAdj : G.Adj u v) (π : Orders V) :
    rankWeight G C k w π - rankWeight G C k w (localSwap (swapBlock G C u v) u v π) =
      signedLocalJump G C k w u v π := by
  classical
  by_cases hl : LocallyAdjacent (swapBlock G C u v) u v π
  · simp only [localSwap, signedLocalJump, ite_eq_left hl]
    by_cases ho : orderRank π u < orderRank π v
    · rw [ite_eq_left ho]
      exact locally_adjacent_score_difference G C k w π hu hv hAdj hl ho
    · rw [ite_eq_right ho]
      have hne : orderRank π u ≠ orderRank π v := fun he => hAdj.ne (orderRank_injective π he)
      have hr : orderRank π v < orderRank π u := by omega
      have hl' : LocallyAdjacent (swapBlock G C v u) v u π := by
        rw [swapBlock_comm G C v u]
        exact (locallyAdjacent_symm _ u v π).mp hl
      have hh := locally_adjacent_score_difference G C k w π hv hu hAdj.symm hl' hr
      rwa [swapOrder_comm v u π, edgeJump_reverse] at hh
  · simp only [localSwap, signedLocalJump, ite_eq_right hl, sub_self]

theorem signedLocalJump_local (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    (u v : V) (π τ : Orders V)
    (he : relativeOrder π (swapBlock G C u v) = relativeOrder τ (swapBlock G C u v)) :
    signedLocalJump G C k w u v π = signedLocalJump G C k w u v τ := by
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
  have ha := locallyAdjacent_congr B π τ hu hv he
  have ho := relative_comparison_congr B π τ he hu hv
  have hj : edgeJump G C k w u v π = edgeJump G C k w u v τ := by
    unfold edgeJump
    rw [edgeBefore_congr G C B π τ hu hv hNu he, edgeBefore_congr G C B π τ hv hu hNv he]
  by_cases hπ : LocallyAdjacent (swapBlock G C u v) u v π
  · have hτ : LocallyAdjacent (swapBlock G C u v) u v τ := ha.mp hπ
    by_cases hπo : orderRank π u < orderRank π v
    · have hτo := ho.mp hπo
      simp only [signedLocalJump, ite_eq_left hπ, ite_eq_left hτ, ite_eq_left hπo, ite_eq_left hτo, hj]
    · have hτo : ¬ orderRank τ u < orderRank τ v := fun hh => hπo (ho.mpr hh)
      simp only [signedLocalJump, ite_eq_left hπ, ite_eq_left hτ, ite_eq_right hπo, ite_eq_right hτo, hj]
  · have hτ : ¬ LocallyAdjacent (swapBlock G C u v) u v τ := fun hh => hπ (ha.mpr hh)
    simp only [signedLocalJump, ite_eq_right hπ, ite_eq_right hτ]

theorem local_repairGain_local (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) (hAdj : G.Adj u v) (π τ : Orders V)
    (he : relativeOrder π (swapBlock G C u v) = relativeOrder τ (swapBlock G C u v)) :
    repairGain (rankWeight G C k w) (localSwap (swapBlock G C u v) u v) π =
      repairGain (rankWeight G C k w) (localSwap (swapBlock G C u v) u v) τ := by
  have h₁ := localSwap_signed_jump G C k w hu hv hAdj π
  have h₂ := localSwap_signed_jump G C k w hu hv hAdj τ
  have hh := signedLocalJump_local G C k w u v π τ he
  unfold repairGain
  congr 1
  linarith

theorem localSwap_rank_fixed (B : Finset V) {u v x : V} (hu : u ∈ B) (hv : v ∈ B)
    (hx : x ∉ B) (π : Orders V) : orderRank (localSwap B u v π) x = orderRank π x := by
  classical
  have hxu : x ≠ u := fun he => hx (he.symm ▸ hu)
  have hxv : x ≠ v := fun he => hx (he.symm ▸ hv)
  unfold localSwap
  split_ifs
  · rw [swapOrder_rank, Equiv.swap_apply_of_ne_of_ne hxu hxv]
  · rfl

theorem relativeOrder_localSwap_disjoint (A B : Finset V) {u v : V} (hu : u ∈ B) (hv : v ∈ B)
    (hAB : Disjoint A B) (π : Orders V) :
    relativeOrder (localSwap B u v π) A = relativeOrder π A := by
  apply orders_ext_of_comparisons
  intro x y
  rw [relativeOrder_lt_iff, relativeOrder_lt_iff]
  have hx : x.val ∉ B := fun hh => disjoint_left.mp hAB x.property hh
  have hy : y.val ∉ B := fun hh => disjoint_left.mp hAB y.property hh
  rw [localSwap_rank_fixed B hu hv hx, localSwap_rank_fixed B hu hv hy]

/-- A swap on a disjoint block preserves the other edge's positive gain,
including its sign and local-adjacency trigger. -/
theorem disjoint_local_repairGain (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    {u v a b : V} (hu : u ∈ C) (hv : v ∈ C) (hAdj : G.Adj u v)
    (hdis : Disjoint (swapBlock G C u v) (swapBlock G C a b)) (π : Orders V) :
    repairGain (rankWeight G C k w) (localSwap (swapBlock G C u v) u v)
      (localSwap (swapBlock G C a b) a b π) =
    repairGain (rankWeight G C k w) (localSwap (swapBlock G C u v) u v) π := by
  apply local_repairGain_local G C k w hu hv hAdj
  exact relativeOrder_localSwap_disjoint _ _ (mem_insert_self _ _)
    (mem_insert_of_mem (mem_insert_self _ _)) hdis π

end DirectionA
