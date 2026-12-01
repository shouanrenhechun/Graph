import DirectionA.CriticalZeroClassification

namespace DirectionA
open Finset ForestBipartite DominationTransfer
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem critical_block_no_core_cross {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) {u : V}
    (hu : u ∈ criticalPositiveCore K) :
    ∀ x ∈ closedWithin G K.C u, ∀ y ∈ K.C, y ∉ closedWithin G K.C u → ¬ G.Adj x y := by
  classical
  intro x hx y hy hny hxy
  have hh := (block_member_same (critical_core_twin_edges K hK k hMax heq) (mem_filter.mp hu).1 hx).2
  have hyB : y ∈ closedWithin G K.C x := mem_insert_of_mem (mem_filter.mpr ⟨hy,hxy⟩)
  exact hny (hh ▸ hyB)

/-- Change the optimum inside one positive clique, with all other choices
fixed. A prescribed subset of at most k+1 vertices can be avoided. -/
theorem critical_replace_choice_avoiding {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2)
    (A : Finset V) (hA : CoreOptimum K k A) {u : V} (hu : u ∈ criticalPositiveCore K)
    (E : Finset V) (hEB : E ⊆ closedWithin G K.C u) (hE : E.card ≤ k+1) :
    ∃ A' : Finset V, CoreOptimum K k A' ∧ Disjoint A' E ∧
      ∀ z, z ∉ closedWithin G K.C u → (z ∈ A' ↔ z ∈ A) := by
  classical
  let B := closedWithin G K.C u
  have hb := critical_positive_block K hK k hMax heq hu
  have hsize : k+1 ≤ (B \ E).card := by
    have hc := card_sdiff_add_card_inter B E
    have hi : (B ∩ E).card ≤ E.card := card_le_card inter_subset_right
    have hbcard : B.card = 2*k+2 := hb.1
    omega
  obtain ⟨T,hT,hTc⟩ := exists_subset_card_eq hsize
  have hTB : T ⊆ B := hT.trans sdiff_subset
  have hconst : ∀ x ∈ B, ∀ y ∈ B, (K.part x).card = (K.part y).card := by
    intro x hx y hy
    exact (mem_filter.mp (hb.2.1 hx)).2.trans (mem_filter.mp (hb.2.1 hy)).2.symm
  have hnew := replace_coreOptimum_clique K k A B T hA
    (closedWithin_subset (mem_filter.mp hu).1) hb.2.2
    (critical_block_no_core_cross K hK k hMax heq hu) hconst hTB hTc
  refine ⟨(A \ B) ∪ T,hnew,?_,?_⟩
  · apply disjoint_left.mpr
    intro x hx hxE
    rcases mem_union.mp hx with hx | hx
    · exact (mem_sdiff.mp hx).2 (hEB hxE)
    · exact (mem_sdiff.mp (hT hx)).2 hxE
  · intro z hz
    have hn : z ∉ T := fun h => hz (hTB h)
    simp [B,hz,hn]

theorem critical_choice_avoiding_two {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) {u v : V}
    (hu : u ∈ criticalPositiveCore K) (hv : v ∈ criticalPositiveCore K)
    (hallow : 1 ≤ k ∨ u = v ∨ closedWithin G K.C u ≠ closedWithin G K.C v) :
    ∃ A : Finset V, CoreOptimum K k A ∧ u ∉ A ∧ v ∉ A := by
  classical
  obtain ⟨A,hA⟩ := exists_coreOptimum K k
  by_cases he : closedWithin G K.C u = closedWithin G K.C v
  · let E : Finset V := {u,v}
    have hEB : E ⊆ closedWithin G K.C u := by
      intro z hz
      simp only [E,mem_insert,mem_singleton] at hz
      rcases hz with hz | hz <;> subst z
      · exact mem_insert_self _ _
      · have hvB : v ∈ closedWithin G K.C v := mem_insert_self _ _
        exact he.symm ▸ hvB
    have hE : E.card ≤ k+1 := by
      rcases hallow with hk | huv | hn
      · have hc : E.card ≤ 2 := (card_insert_le _ _).trans (by simp)
        omega
      · subst v
        simp [E]
      · exact (hn he).elim
    obtain ⟨B,hB,hd,_⟩ := critical_replace_choice_avoiding K hK k hMax heq A hA hu E hEB hE
    exact ⟨B,hB,fun h => disjoint_left.mp hd h (by simp [E]),
      fun h => disjoint_left.mp hd h (by simp [E])⟩
  · obtain ⟨B,hB,hdu,_⟩ := critical_replace_choice_avoiding K hK k hMax heq A hA hu {u}
      (singleton_subset_iff.mpr (mem_insert_self _ _)) (by simp)
    obtain ⟨D,hD,hdv,hpres⟩ := critical_replace_choice_avoiding K hK k hMax heq B hB hv {v}
      (singleton_subset_iff.mpr (mem_insert_self _ _)) (by simp)
    have huOut : u ∉ closedWithin G K.C v := by
      intro hm
      exact he (block_member_same (critical_core_twin_edges K hK k hMax heq) (mem_filter.mp hv).1 hm).2
    refine ⟨D,hD,?_,fun h => disjoint_left.mp hdv h (mem_singleton_self _)⟩
    intro huD
    exact disjoint_left.mp hdu ((hpres u huOut).mp huD) (mem_singleton_self _)

end DirectionA
