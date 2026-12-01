import DirectionA.CoreBlocks

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A maximum-weight k-degenerate core selection avoiding a prescribed
small set, with exactly k+1 vertices from every complete core component. -/
theorem block_selection_avoiding (G : SimpleGraph V) (C : Finset V) (k : ℕ)
    (w : V → ℝ) (ht : TwinEdges G C) (hw : ∀ v ∈ C, 0 ≤ w v)
    (hconstant : ∀ S ∈ coreBlocks G C, ∀ x ∈ S, ∀ y ∈ S, w x = w y)
    (E : Finset V) (hsize : ∀ S ∈ coreBlocks G C, k + 1 + E.card ≤ S.card) :
    ∃ A : Finset V, A ⊆ C ∧ Disjoint A E ∧ DegenerateOn G k A ∧
      (∀ v ∈ C, v ∉ A → ∃ a ∈ A, G.Adj a v) ∧
      (∑ v ∈ A, w v) = beta C (DegenerateOn G k) (degenerate_empty G k) w := by
  classical
  let blocks := coreBlocks G C
  have hSc : ∀ S ∈ blocks, S ⊆ C := by
    intro S hS
    obtain ⟨v, hv, rfl⟩ := (mem_coreBlocks G C S).mp hS
    exact closedWithin_subset hv
  have hclique : ∀ S ∈ blocks, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y := by
    intro S hS
    obtain ⟨v, hv, rfl⟩ := (mem_coreBlocks G C S).mp hS
    exact block_clique ht hv
  have hex : ∀ S : Finset V, ∃ T : Finset V,
      S ∈ blocks → T ⊆ S \ E ∧ T.card = k + 1 := by
    intro S
    by_cases hS : S ∈ blocks
    · have hh : k + 1 ≤ (S \ E).card := by
        have hle := card_sdiff_add_card_inter S E
        have hI : (S ∩ E).card ≤ E.card := card_le_card inter_subset_right
        have hs := hsize S hS
        omega
      obtain ⟨T, hT, hc⟩ := exists_subset_card_eq hh
      exact ⟨T, fun _ => ⟨hT, hc⟩⟩
    · exact ⟨∅, fun hh => (hS hh).elim⟩
  choose T hT using hex
  let A := blocks.biUnion T
  have hTsub : ∀ S ∈ blocks, T S ⊆ S := fun S hS => (hT S hS).1.trans sdiff_subset
  have hAC : A ⊆ C := by
    intro x hx
    obtain ⟨S, hS, hxS⟩ := mem_biUnion.mp hx
    exact hSc S hS (hTsub S hS hxS)
  have hTE : Disjoint A E := by
    apply disjoint_left.mpr
    intro x hx hxE
    obtain ⟨S, hS, hxS⟩ := mem_biUnion.mp hx
    exact (mem_sdiff.mp ((hT S hS).1 hxS)).2 hxE
  have hdeg : DegenerateOn G k A := by
    intro U hUA hUne
    obtain ⟨v, hv⟩ := hUne
    obtain ⟨S, hS, hvT⟩ := mem_biUnion.mp (hUA hv)
    refine ⟨v, hv, ?_⟩
    have hn : neighbors G U v ⊆ (T S).erase v := by
      intro x hx
      obtain ⟨hxU, hvx⟩ := mem_filter.mp hx
      obtain ⟨R, hR, hxT⟩ := mem_biUnion.mp (hUA hxU)
      have hRS : S = R := by
        by_contra hne
        exact coreBlocks_no_cross ht hS hR hne v (hTsub S hS hvT) x (hTsub R hR hxT) hvx
      exact mem_erase.mpr ⟨Ne.symm hvx.ne, hRS.symm ▸ hxT⟩
    have hh := card_le_card hn
    rw [card_erase_of_mem hvT, (hT S hS).2] at hh
    exact hh
  have hdom : ∀ v ∈ C, v ∉ A → ∃ a ∈ A, G.Adj a v := by
    intro v hv hvA
    let S := closedWithin G C v
    have hS : S ∈ blocks := mem_image.mpr ⟨v, hv, rfl⟩
    have hne : (T S).Nonempty := card_pos.mp (by rw [(hT S hS).2]; omega)
    obtain ⟨a, ha⟩ := hne
    have haA : a ∈ A := mem_biUnion.mpr ⟨S, hS, ha⟩
    have hav : a ≠ v := by intro he; exact hvA (he ▸ haA)
    refine ⟨a, haA, ?_⟩
    exact hclique S hS a (hTsub S hS ha) v (mem_insert_self _ _) hav
  obtain ⟨F, hFC, hF, hbeta⟩ := beta_attained C (DegenerateOn G k) (degenerate_empty G k) w
  have hFcover : blocks.biUnion (fun S => F ∩ S) = F := by
    ext x
    simp only [mem_biUnion, mem_inter]
    constructor
    · rintro ⟨S, _, hx, _⟩; exact hx
    · intro hx
      have hxC := hFC hx
      exact ⟨closedWithin G C x, mem_image.mpr ⟨x, hxC, rfl⟩, hx, mem_insert_self _ _⟩
  have hdisjT : ∀ S ∈ blocks, ∀ R ∈ blocks, S ≠ R → Disjoint (T S) (T R) := by
    intro S hS R hR hne
    exact (coreBlocks_disjoint ht S hS R hR hne).mono (hTsub S hS) (hTsub R hR)
  have hdisjF : ∀ S ∈ blocks, ∀ R ∈ blocks, S ≠ R → Disjoint (F ∩ S) (F ∩ R) := by
    intro S hS R hR hne
    exact (coreBlocks_disjoint ht S hS R hR hne).mono inter_subset_right inter_subset_right
  have hweight : (∑ v ∈ F, w v) ≤ ∑ v ∈ A, w v := by
    rw [← hFcover, sum_biUnion hdisjF]
    change _ ≤ ∑ v ∈ blocks.biUnion T, w v
    rw [sum_biUnion hdisjT]
    apply sum_le_sum
    intro S hS
    obtain ⟨v, hv, rfl⟩ := (mem_coreBlocks G C S).mp hS
    have hvS : v ∈ closedWithin G C v := mem_insert_self _ _
    have hc : (F ∩ closedWithin G C v).card ≤ k + 1 :=
      degenerate_cliqueBound hF _ inter_subset_left (by
        intro x hx y hy hxy
        exact block_clique ht hv x (mem_inter.mp hx).2 y (mem_inter.mp hy).2 hxy)
    have hsumF : (∑ x ∈ F ∩ closedWithin G C v, w x) =
        ((F ∩ closedWithin G C v).card : ℝ) * w v := by
      calc
        _ = ∑ _x ∈ F ∩ closedWithin G C v, w v := by
          apply sum_congr rfl
          intro x hx
          exact hconstant _ hS x (mem_inter.mp hx).2 v hvS
        _ = _ := by simp
    have hsumT : (∑ x ∈ T (closedWithin G C v), w x) = (k + 1 : ℕ) * w v := by
      calc
        _ = ∑ _x ∈ T (closedWithin G C v), w v := by
          apply sum_congr rfl
          intro x hx
          exact hconstant _ hS x (hTsub _ hS hx) v hvS
        _ = _ := by simp [(hT _ hS).2]
    rw [hsumF, hsumT]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hw v hv)
  have hAle : (∑ v ∈ A, w v) ≤ beta C (DegenerateOn G k) (degenerate_empty G k) w := by
    have hmem : A ∈ feasibleSelections C (DegenerateOn G k) := by
      simp only [feasibleSelections, mem_filter, mem_powerset]
      exact ⟨hAC, hdeg⟩
    exact Finset.le_sup' (fun F : Finset V => ∑ v ∈ F, w v) hmem
  exact ⟨A, hAC, hTE, hdeg, hdom, le_antisymm hAle (hbeta ▸ hweight)⟩

end DirectionA
