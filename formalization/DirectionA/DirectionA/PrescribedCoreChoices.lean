import DirectionA.CoreSelectionReplacement

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]

theorem replacement_inter_self (A B T : Finset V) (hT : T ⊆ B) : ((A \ B) ∪ T) ∩ B = T := by
  classical
  ext x
  simp only [mem_inter, mem_union, mem_sdiff]
  constructor
  · rintro ⟨hx | hx, hxB⟩
    · exact (hx.2 hxB).elim
    · exact hx
  · intro hx; exact ⟨Or.inr hx, hT hx⟩

theorem replacement_inter_disjoint (A B T D : Finset V) (hT : T ⊆ B) (hBD : Disjoint B D) :
    ((A \ B) ∪ T) ∩ D = A ∩ D := by
  classical
  ext x
  simp only [mem_inter, mem_union, mem_sdiff]
  constructor
  · rintro ⟨hx | hx, hxD⟩
    · exact ⟨hx.1, hxD⟩
    · exact (disjoint_left.mp hBD (hT hx) hxD).elim
  · rintro ⟨hxA, hxD⟩
    exact ⟨Or.inl ⟨hxA, fun hxB => disjoint_left.mp hBD hxB hxD⟩, hxD⟩

/-- Prescribe every local choice simultaneously, while retaining an actual
maximum-weight dominating feasible selection of the entire original core. -/
theorem exists_prescribed_coreOptimum {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (s : Finset ι) (B T : ι → Finset V)
    (hBC : ∀ i ∈ s, B i ⊆ K.C)
    (hclique : ∀ i ∈ s, ∀ x ∈ B i, ∀ y ∈ B i, x ≠ y → G.Adj x y)
    (hcross : ∀ i ∈ s, ∀ x ∈ B i, ∀ y ∈ K.C, y ∉ B i → ¬ G.Adj x y)
    (hconstant : ∀ i ∈ s, ∀ x ∈ B i, ∀ y ∈ B i, (K.part x).card = (K.part y).card)
    (hdis : PairwiseBlocks s B) (hT : ∀ i ∈ s, T i ⊆ B i ∧ (T i).card = k + 1) :
    ∃ A : Finset V, CoreOptimum K k A ∧ ∀ i ∈ s, A ∩ B i = T i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨A, hA⟩ := exists_coreOptimum K k
    exact ⟨A, hA, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨A, hA, hpres⟩ := ih
      (fun j hj => hBC j (mem_insert_of_mem hj))
      (fun j hj => hclique j (mem_insert_of_mem hj))
      (fun j hj => hcross j (mem_insert_of_mem hj))
      (fun j hj => hconstant j (mem_insert_of_mem hj))
      (fun a ha b hb hne => hdis a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hne)
      (fun j hj => hT j (mem_insert_of_mem hj))
    have hi' := mem_insert_self i s
    refine ⟨(A \ B i) ∪ T i, replace_coreOptimum_clique K k A (B i) (T i) hA
      (hBC i hi') (hclique i hi') (hcross i hi') (hconstant i hi') (hT i hi').1 (hT i hi').2, ?_⟩
    intro j hj
    rcases mem_insert.mp hj with hji | hj
    · subst j; exact replacement_inter_self A (B i) (T i) (hT i hi').1
    · rw [replacement_inter_disjoint A (B i) (T i) (B j) (hT i hi').1
        (hdis i hi' j (mem_insert_of_mem hj) (by intro he; exact hi (he ▸ hj)))]
      exact hpres j hj

theorem exists_clean_prescribed_coreOptimum {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (s : Finset ι) (c : ι → K.C) (T : ι → Finset V)
    (hclean : ∀ i ∈ s, CleanCoreAt G K.C (goodCores K Δ k) (c i))
    (hdis : PairwiseBlocks s (fun i => closedWithin G K.C (c i).val))
    (hT : ∀ i ∈ s, T i ⊆ closedWithin G K.C (c i).val ∧ (T i).card = k + 1) :
    ∃ A : Finset V, CoreOptimum K k A ∧ ∀ i ∈ s, A ∩ closedWithin G K.C (c i).val = T i := by
  classical
  apply exists_prescribed_coreOptimum K k s (fun i => closedWithin G K.C (c i).val) T
  · intro i hi; exact closedWithin_subset (c i).property
  · intro i hi; exact clean_closed_clique K Δ k (hclean i hi)
  · intro i hi x hx y hy hyn hxy
    have hyx : y ∈ closedWithin G K.C x := mem_insert_of_mem (mem_filter.mpr ⟨hy, hxy⟩)
    rw [clean_closed_member_same G K.C _ (hclean i hi) hx] at hyx
    exact hyn hyx
  · intro i hi x hx y hy
    exact (clean_part_card_same K Δ k (hclean i hi) hx).trans (clean_part_card_same K Δ k (hclean i hi) hy).symm
  · exact hdis
  · exact hT

theorem exists_clean_core_choice_family {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    {Ω : Type*} (s : Finset ι) (c : ι → K.C) (T : Ω → ι → Finset V)
    (hclean : ∀ i ∈ s, CleanCoreAt G K.C (goodCores K Δ k) (c i))
    (hdis : PairwiseBlocks s (fun i => closedWithin G K.C (c i).val))
    (hT : ∀ ω i, i ∈ s → T ω i ⊆ closedWithin G K.C (c i).val ∧ (T ω i).card = k + 1) :
    ∃ A : Ω → Finset V, (∀ ω, CoreOptimum K k (A ω)) ∧
      ∀ ω i, i ∈ s → A ω ∩ closedWithin G K.C (c i).val = T ω i := by
  classical
  have hex := fun ω => exists_clean_prescribed_coreOptimum K Δ k s c (T ω) hclean hdis (hT ω)
  choose A hA using hex
  exact ⟨A, fun ω => (hA ω).1, fun ω => (hA ω).2⟩

end DirectionA
