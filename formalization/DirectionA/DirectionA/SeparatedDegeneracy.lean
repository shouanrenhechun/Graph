import DirectionA.SavingCertificates

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

/-- Degeneracy is preserved by unions of induced parts with no edges between
distinct parts. The subsets tested in the definition are actual graph subsets. -/
theorem degenerate_biUnion_separated (G : SimpleGraph V) (k : ℕ) (F : Finset I)
    (T : I → Finset V) (hdeg : ∀ c ∈ F, DegenerateOn G k (T c))
    (hcross : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → ∀ x ∈ T c, ∀ y ∈ T d, ¬ G.Adj x y) :
    DegenerateOn G k (F.biUnion T) := by
  intro U hU hne
  obtain ⟨v,hv⟩ := hne
  obtain ⟨c,hc,hvc⟩ := mem_biUnion.mp (hU hv)
  have hTne : (U ∩ T c).Nonempty := ⟨v,mem_inter.mpr ⟨hv,hvc⟩⟩
  obtain ⟨w,hw,hd⟩ := hdeg c hc (U ∩ T c) inter_subset_right hTne
  refine ⟨w,(mem_inter.mp hw).1,?_⟩
  have hsub : neighbors G U w ⊆ neighbors G (U ∩ T c) w := by
    intro z hz
    obtain ⟨hzU,hwz⟩ := mem_filter.mp hz
    obtain ⟨d,hdF,hzd⟩ := mem_biUnion.mp (hU hzU)
    by_cases hdc : d = c
    · subst d
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hzU,hzd⟩,hwz⟩
    · exact (hcross c hc d hdF (fun he => hdc he.symm) w (mem_inter.mp hw).2 z hzd hwz).elim
  exact (card_le_card hsub).trans hd

end DirectionA
