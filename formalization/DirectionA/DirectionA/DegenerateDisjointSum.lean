import DirectionA.OrdinaryDisjointSum

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem degreeIn_disjoint_sum_left (G : SimpleGraph V) (H : SimpleGraph W)
    (T : Finset (V ⊕ W)) (v : V) :
    degreeIn (G ⊕g H) T (Sum.inl v) = degreeIn G T.toLeft v := by
  have he : neighbors (G ⊕g H) T (Sum.inl v) =
      (neighbors G T.toLeft v).image Sum.inl := by
    ext (x | y) <;> simp [neighbors]
  rw [degreeIn, he, card_image_of_injective _ Sum.inl_injective]
  rfl

theorem degreeIn_disjoint_sum_right (G : SimpleGraph V) (H : SimpleGraph W)
    (T : Finset (V ⊕ W)) (v : W) :
    degreeIn (G ⊕g H) T (Sum.inr v) = degreeIn H T.toRight v := by
  have he : neighbors (G ⊕g H) T (Sum.inr v) =
      (neighbors H T.toRight v).image Sum.inr := by
    ext (x | y) <;> simp [neighbors]
  rw [degreeIn, he, card_image_of_injective _ Sum.inr_injective]
  rfl

theorem degenerate_disjoint_sum_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (k : ℕ) (D : Finset (V ⊕ W)) :
    DegenerateOn (G ⊕g H) k D ↔
      DegenerateOn G k D.toLeft ∧ DegenerateOn H k D.toRight := by
  constructor
  · intro h
    constructor
    · intro T hT hne
      have hs : T.image Sum.inl ⊆ D := by
        intro x hx
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
        simpa using hT hv
      obtain ⟨u,hu,hd⟩ := h _ hs (hne.image Sum.inl)
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      refine ⟨v,hv,?_⟩
      simpa only [degreeIn_image G (G ⊕g H) Sum.inl Sum.inl_injective (fun _ _ => Iff.rfl)] using hd
    · intro T hT hne
      have hs : T.image Sum.inr ⊆ D := by
        intro x hx
        obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
        simpa using hT hv
      obtain ⟨u,hu,hd⟩ := h _ hs (hne.image Sum.inr)
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      refine ⟨v,hv,?_⟩
      simpa only [degreeIn_image H (G ⊕g H) Sum.inr Sum.inr_injective (fun _ _ => Iff.rfl)] using hd
  · rintro ⟨hl,hr⟩ T hT hne
    by_cases hL : T.toLeft.Nonempty
    · have hs : T.toLeft ⊆ D.toLeft := by
        intro v hv
        simpa using hT (show Sum.inl v ∈ T by simpa using hv)
      obtain ⟨v,hv,hd⟩ := hl _ hs hL
      exact ⟨Sum.inl v,by simpa using hv,by simpa only [degreeIn_disjoint_sum_left] using hd⟩
    · have hR : T.toRight.Nonempty := by
        obtain ⟨(v | w),h⟩ := hne
        · exact (hL ⟨v,by simpa using h⟩).elim
        · exact ⟨w,by simpa using h⟩
      have hs : T.toRight ⊆ D.toRight := by
        intro v hv
        simpa using hT (show Sum.inr v ∈ T by simpa using hv)
      obtain ⟨v,hv,hd⟩ := hr _ hs hR
      exact ⟨Sum.inr v,by simpa using hv,by simpa only [degreeIn_disjoint_sum_right] using hd⟩

/-- Exact additivity for the actual k-degenerate domination minimum. -/
theorem gammaK_disjoint_sum (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    gammaK (G ⊕g H) k = gammaK G k + gammaK H k := by
  apply le_antisymm
  · obtain ⟨D,hD,hd,hc⟩ := gamma_spec G (DegenerateOn G k) (exists_degenerate_dominating G k)
    obtain ⟨E,hE,he,hec⟩ := gamma_spec H (DegenerateOn H k) (exists_degenerate_dominating H k)
    have hdeg : DegenerateOn (G ⊕g H) k (D.disjSum E) :=
      (degenerate_disjoint_sum_iff G H k _).mpr (by simpa using And.intro hd he)
    have hu := gamma_le (G ⊕g H) (DegenerateOn (G ⊕g H) k)
      (exists_degenerate_dominating _ k) (dominates_disjoint_sum hD hE) hdeg
    change gammaK (G ⊕g H) k ≤ (D.disjSum E).card at hu
    rw [card_disjSum, hc, hec] at hu
    exact hu
  · obtain ⟨D,hD,hd,hc⟩ := gamma_spec (G ⊕g H) (DegenerateOn (G ⊕g H) k)
      (exists_degenerate_dominating _ k)
    obtain ⟨hl,hr⟩ := (degenerate_disjoint_sum_iff G H k D).mp hd
    have hL := gamma_le G (DegenerateOn G k) (exists_degenerate_dominating G k)
      (dominates_disjoint_sum_left hD) hl
    have hR := gamma_le H (DegenerateOn H k) (exists_degenerate_dominating H k)
      (dominates_disjoint_sum_right hD) hr
    have hs := card_toLeft_add_card_toRight (u := D)
    change gammaK G k ≤ D.toLeft.card at hL
    change gammaK H k ≤ D.toRight.card at hR
    change D.card = gammaK (G ⊕g H) k at hc
    omega

end DirectionA
