import DirectionA.GraphPrefixIntegral
import DirectionA.SwitchIntegralBound
import DirectionA.PolynomialGain

namespace DirectionA
open Finset ForestBipartite DominationTransfer MeasureTheory
open scoped BigOperators Interval
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def blockNeighborSet (B D : Finset V) : Finset B := by
  classical exact univ.filter fun x => x.val ∈ D

theorem mem_blockNeighborSet (B D : Finset V) (x : B) : x ∈ blockNeighborSet B D ↔ x.val ∈ D := by
  classical simp [blockNeighborSet]

theorem blockNeighborSet_card (B D : Finset V) (hD : D ⊆ B) :
    (blockNeighborSet B D).card = D.card := by
  classical
  apply card_bij (fun x _ => x.val)
  · intro x hx
    exact (mem_blockNeighborSet B D x).mp hx
  · intro x hx y hy he
    exact Subtype.ext he
  · intro y hy
    exact ⟨⟨y, hD hy⟩, (mem_blockNeighborSet B D _).mpr hy, rfl⟩

theorem subtypePrefixCount_eq_inter (B D : Finset V) (S : Finset B) :
    subtypePrefixCount B D S = (S ∩ blockNeighborSet B D).card := by
  classical
  unfold subtypePrefixCount
  congr 1
  ext x
  simp [mem_blockNeighborSet]

theorem blockNeighborSet_subset_remainder (B D : Finset V) {u v : V}
    (hu : u ∈ B) (hv : v ∈ B) (huD : u ∉ D) (hvD : v ∉ D) :
    blockNeighborSet B D ⊆ prefixRemainder ∅ (⟨u, hu⟩ : B) ⟨v, hv⟩ := by
  classical
  intro x hx
  have hxD := (mem_blockNeighborSet B D x).mp hx
  have hxu : x ≠ (⟨u, hu⟩ : B) := by
    intro he
    have he' : x.val = u := congrArg Subtype.val he
    exact huD (he' ▸ hxD)
  have hxv : x ≠ (⟨v, hv⟩ : B) := by
    intro he
    have he' : x.val = v := congrArg Subtype.val he
    exact hvD (he' ▸ hxD)
  simp [prefixRemainder, hxu, hxv]

theorem blockPrefixJump_eq_threshold (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    (u v : V) (S : Finset (swapBlock G C u v)) :
    blockPrefixJump G C k w u v S =
      |thresholdDifference (blockNeighborSet (swapBlock G C u v) ((neighbors G C u).erase v))
        (blockNeighborSet (swapBlock G C u v) ((neighbors G C v).erase u)) k (w u) (w v) S| := by
  simp only [blockPrefixJump, thresholdDifference, subtypePrefixCount_eq_inter]

/-- O.11 for an actual graph edge with a specified private neighbour. -/
theorem graph_prefix_integral_lower_one_side (G : SimpleGraph V) (C : Finset V) (k : ℕ)
    (w : V → ℝ) {u v x : V} (hvC : v ∈ C) (hAdj : G.Adj u v)
    (hx : x ∈ (neighbors G C u).erase v) (hx' : x ∉ (neighbors G C v).erase u)
    (hw : 0 ≤ w u) :
    w u * switchIntegral (degreeIn G C u) k ≤ graphPrefixIntegral G C k w u v := by
  classical
  let X := swapBlock G C u v
  let D := (neighbors G C u).erase v
  let E := (neighbors G C v).erase u
  let A := blockNeighborSet X D
  let B := blockNeighborSet X E
  have huX : u ∈ X := mem_insert_self _ _
  have hvX : v ∈ X := mem_insert_of_mem (mem_insert_self _ _)
  let T := prefixRemainder ∅ (⟨u, huX⟩ : X) ⟨v, hvX⟩
  have hDX : D ⊆ X := by
    intro y hy
    exact mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_of_mem_erase hy)))
  have huD : u ∉ D := by
    intro hh
    exact (mem_filter.mp (mem_of_mem_erase hh)).2.ne rfl
  have hvD : v ∉ D := notMem_erase v _
  have hAT : A ⊆ T := blockNeighborSet_subset_remainder X D huX hvX huD hvD
  let z : X := ⟨x, hDX hx⟩
  have hzA : z ∈ A := (mem_blockNeighborSet X D z).mpr hx
  have hzB : z ∉ B := fun hh => hx' ((mem_blockNeighborSet X E z).mp hh)
  have hh := threshold_integral_lower T A B hAT hzA hzB k (w u) (w v) hw
  have hvN : v ∈ neighbors G C u := mem_filter.mpr ⟨hvC, hAdj⟩
  have hcard : A.card + 1 = degreeIn G C u := by
    change (blockNeighborSet X D).card + 1 = _
    rw [blockNeighborSet_card X D hDX]
    change ((neighbors G C u).erase v).card + 1 = (neighbors G C u).card
    exact card_erase_add_one hvN
  rw [hcard] at hh
  have hf : (fun S => |thresholdDifference A B k (w u) (w v) S|) = blockPrefixJump G C k w u v := by
    funext S
    exact (blockPrefixJump_eq_threshold G C k w u v S).symm
  rw [hf] at hh
  exact hh

/-- Dividing by the local block size gives the actual polynomial repair gain. -/
theorem graph_polynomial_gain_one_side (G : SimpleGraph V) (C : Finset V) (k D : ℕ)
    (w : V → ℝ) (wmin : ℝ) {u v x : V} (hvC : v ∈ C) (hAdj : G.Adj u v)
    (hx : x ∈ (neighbors G C u).erase v) (hx' : x ∉ (neighbors G C v).erase u)
    (hd : 2 * k + 2 ≤ degreeIn G C u) (hdD : degreeIn G C u ≤ D)
    (hrD : (swapBlock G C u v).card ≤ 2 * D) (hwmin : 0 ≤ wmin) (hw : wmin ≤ w u) :
    uniformSwitchCoefficient D k wmin ≤
      graphPrefixIntegral G C k w u v / ((swapBlock G C u v).card : ℝ) := by
  have hr : 1 ≤ (swapBlock G C u v).card :=
    card_pos.mpr ⟨u, mem_insert_self _ _⟩
  have ha := uniform_switch_gain_lower D (degreeIn G C u) k (swapBlock G C u v).card
    (w u) wmin hd hdD hr hrD hwmin hw
  have hb := graph_prefix_integral_lower_one_side G C k w hvC hAdj hx hx' (hwmin.trans hw)
  exact ha.trans (div_le_div_of_nonneg_right hb (Nat.cast_nonneg _))

/-- The integral gain also equals the full-graph finite-order repair average. -/
theorem graph_integral_eq_global_gain (G : SimpleGraph V) (C : Finset V) (k : ℕ)
    (w : V → ℝ) {u v : V} (huv : u ≠ v) :
    graphPrefixIntegral G C k w u v / ((swapBlock G C u v).card : ℝ) =
      (∑ π : Orders V, activeEdgeJump G C k w u v π) /
        (2 * (Fintype.card (Orders V) : ℝ)) := by
  classical
  let X := swapBlock G C u v
  letI : Nonempty (Orders V) := ⟨Fintype.equivFin V⟩
  letI : Nonempty (Orders X) := ⟨Fintype.equivFin X⟩
  have hN : (Fintype.card (Orders V) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hM : (Fintype.card (Orders X) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hu := local_jump_uniform_sum G C k w u v
  have hm : (∑ π : Orders V, activeEdgeJump G C k w u v π) /
      (Fintype.card (Orders V) : ℝ) =
      (∑ ρ : Orders X, activeEdgeJump G C k w u v (extendRelativeOrder X ρ)) /
        (Fintype.card (Orders X) : ℝ) := by
    apply (div_eq_div_iff hN hM).mpr
    nlinarith
  calc
    _ = ((2 / ((swapBlock G C u v).card : ℝ)) * graphPrefixIntegral G C k w u v) / 2 := by ring
    _ = ((∑ ρ : Orders X, activeEdgeJump G C k w u v (extendRelativeOrder X ρ)) /
        (Fintype.card (Orders X) : ℝ)) / 2 := by rw [local_graph_gain_eq_integral G C k w huv]
    _ = ((∑ π : Orders V, activeEdgeJump G C k w u v π) /
        (Fintype.card (Orders V) : ℝ)) / 2 := by rw [hm]
    _ = _ := by ring

theorem activeEdgeJump_comm (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    (u v : V) (π : Orders V) : activeEdgeJump G C k w u v π = activeEdgeJump G C k w v u π := by
  classical
  unfold activeEdgeJump
  rw [swapBlock_comm G C u v, edgeJump_reverse G C k w v u, abs_neg]
  rw [show LocallyAdjacent (swapBlock G C v u) u v π =
    LocallyAdjacent (swapBlock G C v u) v u π from propext (locallyAdjacent_symm _ u v π)]

theorem graph_integral_gain_comm (G : SimpleGraph V) (C : Finset V) (k : ℕ)
    (w : V → ℝ) {u v : V} (huv : u ≠ v) :
    graphPrefixIntegral G C k w u v / ((swapBlock G C u v).card : ℝ) =
      graphPrefixIntegral G C k w v u / ((swapBlock G C v u).card : ℝ) := by
  classical
  rw [graph_integral_eq_global_gain G C k w huv, graph_integral_eq_global_gain G C k w huv.symm]
  congr 1
  exact sum_congr rfl (fun π _ => activeEdgeJump_comm G C k w u v π)

end DirectionA
