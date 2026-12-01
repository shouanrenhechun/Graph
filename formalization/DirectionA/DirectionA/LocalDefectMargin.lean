import DirectionA.LocalUniformGain
import Mathlib.Data.Fintype.Perm

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem threshold_witness_one_side (A B : Finset V) (k : ℕ) (wu wv : ℝ)
    (hwu : 0 ≤ wu) (hwv : 0 ≤ wv) (hA : k ≤ A.card) (hnot : ¬ A ⊆ B) :
    ∃ S ⊆ A ∪ B, min wu wv ≤
      |(if (A ∩ S).card = k then wu else 0) - (if (B ∩ S).card = k then wv else 0)| := by
  classical
  obtain ⟨x, hxA, hxB⟩ : ∃ x ∈ A, x ∉ B := by
    by_contra hn
    push Not at hn
    exact hnot hn
  by_cases hk : k = 0
  · subst k
    refine ⟨{x}, singleton_subset_iff.mpr (mem_union_left _ hxA), ?_⟩
    have hI : A ∩ {x} = {x} := inter_eq_right.mpr (singleton_subset_iff.mpr hxA)
    have hJ : B ∩ {x} = ∅ := by ext y; simp [hxB]
    rw [hI, hJ]
    simpa [abs_of_nonneg hwv] using min_le_right wu wv
  · have hcard : k - 1 ≤ (A.erase x).card := by rw [card_erase_of_mem hxA]; omega
    obtain ⟨R, hRA, hRcard⟩ := exists_subset_card_eq hcard
    let S := insert x R
    have hxR : x ∉ R := fun hh => (notMem_erase x A) (hRA hh)
    have hScard : S.card = k := by dsimp [S]; rw [card_insert_of_notMem hxR, hRcard]; omega
    have hSA : S ⊆ A := insert_subset hxA (hRA.trans (erase_subset _ _))
    have hxS : x ∈ S := mem_insert_self _ _
    have hstrict : B ∩ S ⊂ S := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨inter_subset_right, ?_⟩
      intro he
      exact hxB (mem_inter.mp (he.symm ▸ hxS)).1
    have hlt : (B ∩ S).card < k := by rw [← hScard]; exact card_lt_card hstrict
    refine ⟨S, hSA.trans subset_union_left, ?_⟩
    rw [inter_eq_right.mpr hSA, hScard]
    simpa only [ite_eq_left, ite_eq_right (Nat.ne_of_lt hlt), sub_zero, abs_of_nonneg hwu]
      using min_le_left wu wv

theorem threshold_difference_witness (A B : Finset V) (k : ℕ) (wu wv : ℝ)
    (hwu : 0 ≤ wu) (hwv : 0 ≤ wv) (hA : k ≤ A.card) (hB : k ≤ B.card) (hne : A ≠ B) :
    ∃ S ⊆ A ∪ B, min wu wv ≤
      |(if (A ∩ S).card = k then wu else 0) - (if (B ∩ S).card = k then wv else 0)| := by
  classical
  by_cases hAB : A ⊆ B
  · have hBA : ¬ B ⊆ A := fun hh => hne (Subset.antisymm hAB hh)
    obtain ⟨S, hS, hgap⟩ := threshold_witness_one_side B A k wv wu hwv hwu hB hBA
    refine ⟨S, by simpa only [union_comm] using hS, ?_⟩
    simpa only [min_comm, abs_sub_comm] using hgap
  · exact threshold_witness_one_side A B k wu wv hwu hwv hA hAB

theorem exists_order_comparisons (r : V → ℕ) (hr : Function.Injective r) :
    ∃ π : Orders V, ∀ x y, orderRank π x < orderRank π y ↔ r x < r y := by
  classical
  letI : LinearOrder V := LinearOrder.lift' r hr
  let e := (univ : Finset V).orderIsoOfFin (by simp : (univ : Finset V).card = Fintype.card V)
  let π : Orders V :=
    { toFun := fun x => e.symm ⟨x, mem_univ _⟩
      invFun := fun i => (e i).val
      left_inv := by intro x; simp
      right_inv := by intro i; simp }
  refine ⟨π, ?_⟩
  intro x y
  exact e.symm.lt_iff_lt

/-- Every prescribed prefix can actually occur in a global order with
the desired local adjacency; its endpoint jump is the exact prefix jump. -/
theorem realize_prefix_jump (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    {u v : V} (huv : u ≠ v) (S : Finset V) (hu : u ∉ S) (hv : v ∉ S) :
    ∃ π : Orders V, activeEdgeJump G C k w u v π =
      |(if ((neighbors G C u).erase v ∩ S).card = k then w u else 0) -
        (if ((neighbors G C v).erase u ∩ S).card = k then w v else 0)| := by
  classical
  obtain ⟨π, hπ⟩ := exists_order_comparisons (prefixRank S u v) (prefixRank_injective S u v)
  have huvRank : orderRank π u < orderRank π v := by
    apply (hπ u v).mpr
    exact (prefixRank_before_second S hu hv huv).mpr (Or.inr rfl)
  have hlocal : LocallyAdjacent (swapBlock G C u v) u v π := by
    intro z hz hzu hzv
    rw [hπ z u, hπ z v, prefixRank_before_first S hu hv huv, prefixRank_before_second S hu hv huv]
    simp only [hzu, or_false]
  have hcounts (T : Finset V) :
      (T.filter fun x => orderRank π x < orderRank π u).card = (T ∩ S).card := by
    congr 1
    ext x
    simp only [mem_filter, mem_inter, hπ x u, prefixRank_before_first S hu hv huv]
  refine ⟨π, ?_⟩
  unfold activeEdgeJump
  rw [ite_eq_left hlocal]
  unfold edgeJump edgeBefore
  rw [min_eq_left huvRank.le, min_eq_right huvRank.le, hcounts, hcounts]

/-- A non-twin core edge has a concrete positive local gain witness.
The bound here uses only local-order cardinality, not all graph orders. -/
theorem non_twin_local_margin (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    {u v : V} (huC : u ∈ C) (hvC : v ∈ C) (hAdj : G.Adj u v)
    (hwu : 0 ≤ w u) (hwv : 0 ≤ w v)
    (hdu : k + 1 ≤ degreeIn G C u) (hdv : k + 1 ≤ degreeIn G C v)
    (hne : closedWithin G C u ≠ closedWithin G C v) :
    min (w u) (w v) ≤
      2 * (Fintype.card (Orders (swapBlock G C u v)) : ℝ) * selectionSurplus G C k w := by
  classical
  let A := (neighbors G C u).erase v
  let B := (neighbors G C v).erase u
  have hvN : v ∈ neighbors G C u := mem_filter.mpr ⟨hvC, hAdj⟩
  have huN : u ∈ neighbors G C v := mem_filter.mpr ⟨huC, hAdj.symm⟩
  have hA : k ≤ A.card := by
    dsimp [A]
    rw [card_erase_of_mem hvN]
    change k ≤ degreeIn G C u - 1
    omega
  have hB : k ≤ B.card := by
    dsimp [B]
    rw [card_erase_of_mem huN]
    change k ≤ degreeIn G C v - 1
    omega
  have hAB : A ≠ B := by
    intro he
    apply hne
    unfold closedWithin
    rw [← insert_erase hvN, ← insert_erase huN]
    change insert u (insert v A) = insert v (insert u B)
    rw [he, insert_comm]
  obtain ⟨S, hS, hgain⟩ := threshold_difference_witness A B k (w u) (w v) hwu hwv hA hB hAB
  have hends : ∀ x ∈ A ∪ B, x ≠ u ∧ x ≠ v := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨hxv, hxN⟩ := mem_erase.mp hx
      exact ⟨Ne.symm (mem_filter.mp hxN).2.ne, hxv⟩
    · obtain ⟨hxu, hxN⟩ := mem_erase.mp hx
      exact ⟨hxu, Ne.symm (mem_filter.mp hxN).2.ne⟩
  have huS : u ∉ S := fun hh => (hends u (hS hh)).1 rfl
  have hvS : v ∉ S := fun hh => (hends v (hS hh)).2 rfl
  obtain ⟨π, hπ⟩ := realize_prefix_jump G C k w hAdj.ne S huS hvS
  let X := swapBlock G C u v
  let ρ := relativeOrder π X
  have he : activeEdgeJump G C k w u v π = activeEdgeJump G C k w u v (extendRelativeOrder X ρ) := by
    apply activeEdgeJump_local
    rw [relativeOrder_extend]
  have hnonneg : ∀ η : Orders X, 0 ≤ activeEdgeJump G C k w u v (extendRelativeOrder X η) := by
    intro η
    unfold activeEdgeJump
    split_ifs <;> first | exact abs_nonneg _ | exact le_rfl
  have hsingle := Finset.single_le_sum (fun η (_ : η ∈ (univ : Finset (Orders X))) => hnonneg η) (mem_univ ρ)
  have hbound := local_relative_jump_bound G C k w huC hvC hAdj
  rw [← he, hπ] at hsingle
  exact hgain.trans (hsingle.trans hbound)

theorem swapBlock_card_bound (G : SimpleGraph V) (C : Finset V) {u v : V}
    (hu : u ∈ C) (hv : v ∈ C) (hAdj : G.Adj u v) :
    (swapBlock G C u v).card ≤ degreeIn G C u + degreeIn G C v := by
  classical
  have huN : u ∈ neighbors G C v := mem_filter.mpr ⟨hu, hAdj.symm⟩
  have hvN : v ∈ neighbors G C u := mem_filter.mpr ⟨hv, hAdj⟩
  have he : swapBlock G C u v = neighbors G C u ∪ neighbors G C v := by
    unfold swapBlock
    rw [insert_eq_of_mem (mem_union_left _ hvN), insert_eq_of_mem (mem_union_right _ huN)]
  rw [he]
  exact card_union_le _ _

theorem localOrders_card_factorial (B : Finset V) : Fintype.card (Orders B) = B.card.factorial := by
  change Fintype.card (B ≃ Fin (Fintype.card B)) = _
  rw [Fintype.card_equiv (Fintype.equivFin B), Fintype.card_coe]

/-- A fully graph-theoretic, degree-only coarse margin for one non-twin
good edge. Its factorial constant is deliberately not presented as the
paper's sharper polynomial gain. -/
theorem good_edge_deficit_margin {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ)
    {u v : V} (hu : u ∈ K.C) (hv : v ∈ K.C) (hAdj : G.Adj u v)
    (hgu : (K.part u).card ∈ optimalParameters Δ k ∧ degreeIn G K.C u + (K.part u).card = Δ)
    (hgv : (K.part v).card ∈ optimalParameters Δ k ∧ degreeIn G K.C v + (K.part v).card = Δ)
    (hne : closedWithin G K.C u ≠ closedWithin G K.C v) :
    (1 : ℝ) ≤ 2 * ((2 * Δ).factorial : ℝ) * deficit G Δ k := by
  classical
  have hau := optimal_parameter_bounds Δ k _ hlarge hgu.1
  have hav := optimal_parameter_bounds Δ k _ hlarge hgv.1
  have hdu : k + 1 ≤ degreeIn G K.C u := by omega
  have hdv : k + 1 ≤ degreeIn G K.C v := by omega
  have hwu : (1 : ℝ) ≤ (K.part u).card - (1 : ℝ) := by
    have hh : (2 : ℝ) ≤ (K.part u).card := by exact_mod_cast hau.1
    linarith
  have hwv : (1 : ℝ) ≤ (K.part v).card - (1 : ℝ) := by
    have hh : (2 : ℝ) ≤ (K.part v).card := by exact_mod_cast hav.1
    linarith
  have hm := non_twin_local_margin G K.C k (fun c => (K.part c).card - (1 : ℝ)) hu hv hAdj
    (by linarith) (by linarith) hdu hdv hne
  change _ ≤ 2 * (Fintype.card (Orders (swapBlock G K.C u v)) : ℝ) * selectionGap K k at hm
  have hone : (1 : ℝ) ≤ 2 * (Fintype.card (Orders (swapBlock G K.C u v)) : ℝ) * selectionGap K k :=
    (le_min hwu hwv).trans hm
  have hsize : (swapBlock G K.C u v).card ≤ 2 * Δ := by
    have hh := swapBlock_card_bound G K.C hu hv hAdj
    have hdu' := (K.local_degree_bound Δ hΔ u hu)
    have hdv' := (K.local_degree_bound Δ hΔ v hv)
    omega
  have hcard : Fintype.card (Orders (swapBlock G K.C u v)) ≤ (2 * Δ).factorial := by
    rw [localOrders_card_factorial]
    exact Nat.factorial_le hsize
  have hcardR : (Fintype.card (Orders (swapBlock G K.C u v)) : ℝ) ≤ (2 * Δ).factorial := by exact_mod_cast hcard
  have hgap0 := selectionGap_nonneg K k
  have hgap : selectionGap K k ≤ deficit G Δ k := by
    have hL : 0 ≤ ∑ c ∈ K.C, localLoss Δ k (K.part c).card (degreeIn G K.C c) := by
      apply sum_nonneg
      intro c hc
      exact localLoss_nonneg Δ k _ _ (card_pos.mpr (K.part_nonempty c hc)) (K.local_degree_bound Δ hΔ c hc)
    have hb := allocation_budget K Δ k
    linarith
  have hfirst := mul_le_mul_of_nonneg_right hcardR hgap0
  have hlast := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ 2 * ((2 * Δ).factorial : ℝ))
  nlinarith

theorem near_equality_good_edges_twins {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ)
    (hsmall : deficit G Δ k < 1 / (2 * ((2 * Δ).factorial : ℝ))) :
    ∀ u ∈ K.C, ∀ v ∈ K.C, G.Adj u v →
      ((K.part u).card ∈ optimalParameters Δ k ∧ degreeIn G K.C u + (K.part u).card = Δ) →
      ((K.part v).card ∈ optimalParameters Δ k ∧ degreeIn G K.C v + (K.part v).card = Δ) →
      closedWithin G K.C u = closedWithin G K.C v := by
  intro u hu v hv hAdj hgu hgv
  by_contra hne
  have hm := good_edge_deficit_margin K Δ k hlarge hΔ hu hv hAdj hgu hgv hne
  have hpos : (0 : ℝ) < 2 * ((2 * Δ).factorial : ℝ) := by
    have hh : (0 : ℝ) < (2 * Δ).factorial := by exact_mod_cast Nat.factorial_pos (2 * Δ)
    positivity
  have hlt := (lt_div_iff₀ hpos).mp hsmall
  nlinarith

end DirectionA
