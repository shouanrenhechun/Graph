import DirectionA.MultiBlockBudget

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]

def PairwiseBlocks (s : Finset ι) (B : ι → Finset V) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (B i) (B j)

theorem pairwiseBlocks_insert (s : Finset ι) (B : ι → Finset V) {x : ι}
    (hs : PairwiseBlocks s B) (hx : ∀ y ∈ s, Disjoint (B x) (B y)) : PairwiseBlocks (insert x s) B := by
  intro i hi j hj hne
  rcases mem_insert.mp hi with hiX | hiS
  · subst i
    rcases mem_insert.mp hj with hjX | hjS
    · exact (hne hjX.symm).elim
    · exact hx j hjS
  · rcases mem_insert.mp hj with hjX | hjS
    · subst j
      exact (hx i hiS).symm
    · exact hs i hiS j hjS hne

/-- A largest finite disjoint family is maximal; every omitted candidate
meets one of its blocks. No graph-distance conclusion is assumed here. -/
theorem exists_maximal_block_packing (E : Finset ι) (B : ι → Finset V) :
    ∃ s ⊆ E, PairwiseBlocks s B ∧
      ∀ x ∈ E, x ∉ s → ∃ y ∈ s, ¬ Disjoint (B x) (B y) := by
  classical
  let good := E.powerset.filter fun s => PairwiseBlocks s B
  have hempty : ∅ ∈ good := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (empty_subset E), ?_⟩
    intro i hi
    exact (notMem_empty i hi).elim
  obtain ⟨s, hs, hmax⟩ := good.exists_max_image Finset.card ⟨∅, hempty⟩
  have hsE : s ⊆ E := mem_powerset.mp (mem_filter.mp hs).1
  have hpair : PairwiseBlocks s B := (mem_filter.mp hs).2
  refine ⟨s, hsE, hpair, ?_⟩
  intro x hxE hxs
  by_contra hn
  have hx : ∀ y ∈ s, Disjoint (B x) (B y) := by
    intro y hy
    by_contra hh
    exact hn ⟨y, hy, hh⟩
  have hins : insert x s ∈ good := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hxE hsE), pairwiseBlocks_insert s B hpair hx⟩
  have hc := hmax (insert x s) hins
  rw [card_insert_of_notMem hxs] at hc
  omega

theorem maximal_packing_covers_nonempty (E s : Finset ι) (B : ι → Finset V)
    (hcover : ∀ x ∈ E, x ∉ s → ∃ y ∈ s, ¬ Disjoint (B x) (B y))
    (hne : ∀ x ∈ E, (B x).Nonempty) :
    ∀ x ∈ E, ∃ y ∈ s, (B x ∩ B y).Nonempty := by
  intro x hx
  by_cases hxs : x ∈ s
  · exact ⟨x, hxs, by simpa using hne x hx⟩
  · obtain ⟨y, hy, hh⟩ := hcover x hx hxs
    exact ⟨y, hy, not_disjoint_iff_nonempty_inter.mp hh⟩

/-- An actual maximal graph-block family with both an overlap certificate
for every candidate and the common polynomial repair budget. -/
theorem exists_defect_packing_budget (G : SimpleGraph V) (C : Finset V) (k D : ℕ) (w : V → ℝ)
    (wmin : ℝ) (E : Finset ι) (u v : ι → V)
    (hu : ∀ i ∈ E, u i ∈ C) (hv : ∀ i ∈ E, v i ∈ C) (hAdj : ∀ i ∈ E, G.Adj (u i) (v i))
    (hdu0 : ∀ i ∈ E, 2 * k + 2 ≤ degreeIn G C (u i))
    (hdv0 : ∀ i ∈ E, 2 * k + 2 ≤ degreeIn G C (v i))
    (hdu : ∀ i ∈ E, degreeIn G C (u i) ≤ D) (hdv : ∀ i ∈ E, degreeIn G C (v i) ≤ D)
    (hwmin : 0 ≤ wmin) (hwu : ∀ i ∈ E, wmin ≤ w (u i)) (hwv : ∀ i ∈ E, wmin ≤ w (v i))
    (hne : ∀ i ∈ E, closedWithin G C (u i) ≠ closedWithin G C (v i)) :
    ∃ s ⊆ E, PairwiseBlocks s (fun i => swapBlock G C (u i) (v i)) ∧
      (∀ i ∈ E, ∃ j ∈ s, (swapBlock G C (u i) (v i) ∩ swapBlock G C (u j) (v j)).Nonempty) ∧
      (s.card : ℝ) * uniformSwitchCoefficient D k wmin ≤ selectionSurplus G C k w := by
  obtain ⟨s, hsE, hs, hcover⟩ := exists_maximal_block_packing E (fun i => swapBlock G C (u i) (v i))
  refine ⟨s, hsE, hs, ?_, ?_⟩
  · apply maximal_packing_covers_nonempty E s _ hcover
    intro i hi
    exact ⟨u i, mem_insert_self _ _⟩
  · exact disjoint_polynomial_surplus G C k D w wmin s u v
      (fun i hi => hu i (hsE hi)) (fun i hi => hv i (hsE hi)) (fun i hi => hAdj i (hsE hi)) hs
      (fun i hi => hdu0 i (hsE hi)) (fun i hi => hdv0 i (hsE hi))
      (fun i hi => hdu i (hsE hi)) (fun i hi => hdv i (hsE hi)) hwmin
      (fun i hi => hwu i (hsE hi)) (fun i hi => hwv i (hsE hi)) (fun i hi => hne i (hsE hi))

end DirectionA
