import DirectionA.RankExchange

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem threshold_subset (A B : Finset V) (k : ℕ) (wu wv : ℝ)
    (hwu : 0 < wu) (hwv : 0 < wv) (hA : k ≤ A.card)
    (hex : ∀ S ⊆ A ∪ B, (if (A ∩ S).card = k then wu else 0) =
      (if (B ∩ S).card = k then wv else 0)) : A ⊆ B := by
  classical
  intro x hxA
  by_contra hxB
  by_cases hk : k = 0
  · subst k
    have hs := hex {x} (singleton_subset_iff.mpr (mem_union_left _ hxA))
    have hI : A ∩ {x} = {x} := inter_eq_right.mpr (singleton_subset_iff.mpr hxA)
    have hJ : B ∩ {x} = ∅ := by ext y; simp [hxB]
    rw [hI, hJ] at hs
    norm_num at hs
    linarith
  · have hcard : k - 1 ≤ (A.erase x).card := by rw [card_erase_of_mem hxA]; omega
    obtain ⟨R, hRA, hRcard⟩ := exists_subset_card_eq hcard
    let S := insert x R
    have hxR : x ∉ R := fun hx => (notMem_erase x A) (hRA hx)
    have hScard : S.card = k := by dsimp [S]; rw [card_insert_of_notMem hxR, hRcard]; omega
    have hSA : S ⊆ A := insert_subset hxA (hRA.trans (erase_subset _ _))
    have hxS : x ∈ S := mem_insert_self _ _
    have hstrict : B ∩ S ⊂ S := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨inter_subset_right, ?_⟩
      intro he
      have hh : x ∈ B ∩ S := he.symm ▸ hxS
      exact hxB (mem_inter.mp hh).1
    have hlt : (B ∩ S).card < k := by rw [← hScard]; exact card_lt_card hstrict
    have hs := hex S (hSA.trans (subset_union_left))
    rw [inter_eq_right.mpr hSA, hScard] at hs
    simp only [ite_eq_left, ite_eq_right (Nat.ne_of_lt hlt)] at hs
    linarith

/-- Pure finite-set form of positive-weight adjacent exchange rigidity,
including the separate k=0 argument. -/
theorem finite_threshold_rigidity (A B : Finset V) (k : ℕ) (wu wv : ℝ)
    (hwu : 0 < wu) (hwv : 0 < wv) (hA : k ≤ A.card) (hB : k ≤ B.card)
    (hex : ∀ S ⊆ A ∪ B, (if (A ∩ S).card = k then wu else 0) =
      (if (B ∩ S).card = k then wv else 0)) : A = B ∧ wu = wv := by
  classical
  have hAB := threshold_subset A B k wu wv hwu hwv hA hex
  have hBA := threshold_subset B A k wv wu hwv hwu hB (by
    intro S hS
    exact (hex S (by simpa [union_comm] using hS)).symm)
  have he : A = B := Subset.antisymm hAB hBA
  obtain ⟨S, hSA, hc⟩ := exists_subset_card_eq hA
  have hs := hex S (hSA.trans subset_union_left)
  rw [← he, inter_eq_right.mpr hSA, hc] at hs
  simpa using And.intro he hs

/-- The necessary direction of paper A2.3.3 on every edge of the actual
weighted core: same closed neighbourhood and equal positive weights. -/
theorem positive_selection_edge_rigidity (G : SimpleGraph V) (C : Finset V)
    (k : ℕ) (w : V → ℝ) (hw : ∀ u ∈ C, 0 < w u)
    (hmin : ∀ u ∈ C, k + 1 ≤ degreeIn G C u)
    (heq : beta C (DegenerateOn G k) (degenerate_empty G k) w =
      ∑ v ∈ C, w v * selectionProbability k (degreeIn G C v)) :
    ∀ u ∈ C, ∀ v ∈ C, G.Adj u v →
      closedWithin G C u = closedWithin G C v ∧ w u = w v := by
  classical
  intro u hu v hv hadj
  let A := (neighbors G C u).erase v
  let B := (neighbors G C v).erase u
  have hvN : v ∈ neighbors G C u := mem_filter.mpr ⟨hv, hadj⟩
  have huN : u ∈ neighbors G C v := mem_filter.mpr ⟨hu, hadj.symm⟩
  have hA : k ≤ A.card := by dsimp [A]; rw [card_erase_of_mem hvN]; exact Nat.le_sub_one_of_lt (hmin u hu)
  have hB : k ≤ B.card := by dsimp [B]; rw [card_erase_of_mem huN]; exact Nat.le_sub_one_of_lt (hmin v hv)
  have hends : ∀ x ∈ A ∪ B, x ≠ u ∧ x ≠ v := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨hxv, hxN⟩ := mem_erase.mp hx
      exact ⟨Ne.symm (mem_filter.mp hxN).2.ne, hxv⟩
    · obtain ⟨hxu, hxN⟩ := mem_erase.mp hx
      exact ⟨hxu, Ne.symm (mem_filter.mp hxN).2.ne⟩
  obtain ⟨hAB, hwuv⟩ := finite_threshold_rigidity A B k (w u) (w v) (hw u hu) (hw v hv) hA hB (by
    intro S hS
    have huS : u ∉ S := fun hh => (hends u (hS hh)).1 rfl
    have hvS : v ∉ S := fun hh => (hends v (hS hh)).2 rfl
    have he := prefix_exchange_equation G C k w heq hu hv hadj S huS hvS
    have hIA : A ∩ S = neighbors G C u ∩ S := by
      dsimp [A]
      rw [erase_inter, erase_eq_of_notMem (by simp [hvS])]
    have hIB : B ∩ S = neighbors G C v ∩ S := by
      dsimp [B]
      rw [erase_inter, erase_eq_of_notMem (by simp [huS])]
    rwa [hIA, hIB])
  refine ⟨?_, hwuv⟩
  have hNu : insert v A = neighbors G C u := insert_erase hvN
  have hNv : insert u B = neighbors G C v := insert_erase huN
  unfold closedWithin
  rw [← hNu, ← hNv, hAB, insert_comm]

/-- A zero-deficit graph therefore has a core whose adjacent vertices are
true twins with the same allocation size. -/
theorem equality_core_edge_rigidity {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ) (heq : deficit G Δ k = 0) :
    ∀ u ∈ K.C, ∀ v ∈ K.C, G.Adj u v →
      closedWithin G K.C u = closedWithin G K.C v ∧ (K.part u).card = (K.part v).card := by
  have ht := equality_optimal_saturated K Δ k hlarge hΔ heq
  have hw : ∀ u ∈ K.C, 0 < (K.part u).card - (1 : ℝ) := by
    intro u hu
    have ha := (optimal_parameter_bounds Δ k _ hlarge (ht u hu).1).1
    have hr : (2 : ℝ) ≤ (K.part u).card := by exact_mod_cast ha
    linarith
  have hmin : ∀ u ∈ K.C, k + 1 ≤ degreeIn G K.C u := by
    intro u hu
    have ha := (optimal_parameter_bounds Δ k _ hlarge (ht u hu).1).2
    have hs := (ht u hu).2
    omega
  have hbeta := (equality_budget_rigidity K Δ k hΔ heq).1
  have hr := positive_selection_edge_rigidity G K.C k _ hw hmin (sub_eq_zero.mp hbeta)
  intro u hu v hv hadj
  have hh := hr u hu v hv hadj
  refine ⟨hh.1, ?_⟩
  have hc : ((K.part u).card : ℝ) = (K.part v).card := by linarith [hh.2]
  exact_mod_cast hc

end DirectionA
