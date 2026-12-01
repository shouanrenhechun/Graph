import DirectionA.PairingDeletion

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem pairing_cover_card {G : SimpleGraph V} (M : PerfectPairing G) (D : Finset V)
    (hcover : ∀ v, v ∈ D ∨ M.mate v ∈ D) : Fintype.card V ≤ 2*D.card := by
  have hsub : (univ : Finset V) ⊆ D ∪ D.image M.mate := by
    intro v _
    rcases hcover v with hv | hm
    · exact mem_union_left _ hv
    · exact mem_union_right _ (mem_image.mpr ⟨M.mate v,hm,M.involutive v⟩)
  have hc := card_le_card hsub
  rw [card_univ] at hc
  have hu := card_union_le D (D.image M.mate)
  rw [card_image_of_injective _ M.involutive.injective] at hu
  omega

/-- If an independent dominating set misses a matched pair, its two
dominating neighbors form a genuine independent saving witness. -/
theorem independent_nonsaving_pair_cover {G : SimpleGraph V} (M : PerfectPairing G)
    (hn : ∀ c : SavingTriple V, ¬ (SavingWitness M c ∧ ¬ G.Adj c.2.1 c.2.2))
    (D : Finset V) (hdom : Dominates G D)
    (hind : ∀ x ∈ D, ∀ y ∈ D, ¬ G.Adj x y) :
    ∀ v, v ∈ D ∨ M.mate v ∈ D := by
  intro v
  by_cases hv : v ∈ D
  · exact Or.inl hv
  by_cases hm : M.mate v ∈ D
  · exact Or.inr hm
  obtain ⟨x,hx,hxv⟩ := hdom v hv
  obtain ⟨y,hy,hym⟩ := hdom (M.mate v) hm
  have hxu : x ≠ v := fun he => hv (he ▸ hx)
  have hxm : x ≠ M.mate v := fun he => hm (he ▸ hx)
  have hyu : y ≠ v := fun he => hv (he ▸ hy)
  have hym' : y ≠ M.mate v := fun he => hm (he ▸ hy)
  have hxy : M.mate x ≠ y := fun he => hind x hx y hy (he ▸ M.adjacent x)
  exact (hn (v,x,y) ⟨⟨hxu,hxm,hyu,hym',hxv.symm,hym.symm,hxy⟩,hind x hx y hy⟩).elim

theorem independent_nonsaving_gamma_half {G : SimpleGraph V} (M : PerfectPairing G)
    (hn : ∀ c : SavingTriple V, ¬ (SavingWitness M c ∧ ¬ G.Adj c.2.1 c.2.2)) :
    2*gammaK G 0 = Fintype.card V := by
  obtain ⟨D,hD,hdeg,hc⟩ := gamma_spec G (DegenerateOn G 0) (exists_degenerate_dominating G 0)
  have hl := pairing_cover_card M D
    (independent_nonsaving_pair_cover M hn D hD ((degenerate_zero_iff_independent G D).mp hdeg))
  obtain ⟨A,_,hA,hAdeg,_,hu⟩ := pairing_forced_selection M 0 ∅ (degenerate_empty G 0) (by simp)
  have hg := gamma_le G (DegenerateOn G 0) (exists_degenerate_dominating G 0) hA hAdeg
  change gammaK G 0 ≤ A.card at hg
  change D.card = gammaK G 0 at hc
  omega

end DirectionA
