import DirectionA.HalfRangeClassification

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem cliqueBound_iso_image {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) {D : Finset V} (hD : CliqueBound G k D) :
    CliqueBound H k (D.image e) := by
  intro T hT hcl
  have hsub : T.image e.symm ⊆ D := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    obtain ⟨u,hu,heu⟩ := mem_image.mp (hT hw)
    simpa only [← heu,e.symm_apply_apply] using hu
  have hh := hD (T.image e.symm) hsub (by
    intro u hu v hv hne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
    exact e.symm.map_rel_iff.mpr (hcl x hx y hy (fun he => hne (congrArg e.symm he))))
  rwa [card_image_of_injective _ e.symm.injective] at hh

theorem cliqueBound_componentSelection (G : SimpleGraph V) (c : G.ConnectedComponent)
    (k : ℕ) {D : Finset V} (hD : CliqueBound G k D) :
    CliqueBound c.toSimpleGraph k (componentSelection G c D) := by
  letI : Fintype c := Fintype.ofFinite _
  intro T hT hcl
  have hsub : T.image Subtype.val ⊆ D := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp (hT hw)).2
  have hh := hD (T.image Subtype.val) hsub (by
    intro x hx y hy hne
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    exact hcl u hu v hv (fun he => hne (congrArg Subtype.val he)))
  rwa [card_image_of_injective _ Subtype.val_injective] at hh

theorem cliqueBound_zero_degenerate {G : SimpleGraph V} {D : Finset V}
    (hD : CliqueBound G 0 D) : DegenerateOn G 0 D := by
  have hi : ∀ u ∈ D, ∀ v ∈ D, ¬ G.Adj u v := by
    intro u hu v hv huv
    have hsub : ({u,v} : Finset V) ⊆ D := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hh := hD {u,v} hsub (by
      intro x hx y hy hxy
      simp only [mem_insert,mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact huv
      · exact huv.symm
      · exact (hxy rfl).elim)
    simpa [huv.ne] using hh
  simpa using degenerate_union_independent (degenerate_empty G 0) hi (by simp)

/-- Ordinary domination already pays half the order on either ordinary model. -/
theorem halfComponentModel_dominating_lower {G : SimpleGraph V} (Δ : ℕ)
    (h : HalfComponentModel G Δ) {D : Finset V} (hD : Dominates G D) :
    Fintype.card V ≤ 2*D.card := by
  rcases h with ⟨_,⟨e⟩⟩ | ⟨m,H,_,⟨e⟩⟩
  · have hl := square_dominating_lower (D.image e.symm) (dominates_iso_image e.symm hD)
    rw [card_image_of_injective _ e.symm.injective] at hl
    have hc : Fintype.card V = 4 := by
      simpa using (Fintype.card_congr e.toEquiv).symm
    omega
  · have hl := card_le_card (leafSet_forced H (dominates_iso_image e.symm hD))
    rw [card_leafSet,card_image_of_injective _ e.symm.injective] at hl
    simp only [Fintype.card_fin] at hl
    have hc : Fintype.card V = m*2 := by
      simpa using (Fintype.card_congr e.toEquiv).symm
    rw [hc]
    omega

theorem criticalComponentModel_clique_lower {G : SimpleGraph V} (k : ℕ)
    (h : CriticalComponentModel G k) {D : Finset V} (hD : Dominates G D)
    (hcl : CliqueBound G k D) : Fintype.card V ≤ 2*D.card := by
  rcases h with hh | hd
  · exact halfComponentModel_dominating_lower (2*k+3) hh hD
  · obtain ⟨e⟩ := hd
    have hl := DominationTransfer.corona_lower (2*k+2) 2 k (by omega) (by omega)
      (dominates_iso_image e.symm hD) (cliqueBound_iso_image e.symm k hcl)
    rw [card_image_of_injective _ e.symm.injective] at hl
    have hc : Fintype.card V = (2*k+2)*3 := by
      simpa [CoronaVertex] using (Fintype.card_congr e.toEquiv).symm
    have hd : 2*k+2-k-1=k+1 := by omega
    rw [hd] at hl
    omega

theorem cubicIndependentModel_clique_lower {G : SimpleGraph V}
    (h : CubicIndependentModel G) {D : Finset V} (hD : Dominates G D)
    (hcl : CliqueBound G 0 D) : Fintype.card V ≤ 2*D.card := by
  have hl := gamma_le G (DegenerateOn G 0) (exists_degenerate_dominating G 0)
    hD (cliqueBound_zero_degenerate hcl)
  change gammaK G 0 ≤ D.card at hl
  rw [cubicIndependentModel_card h]
  omega

theorem halfRangeComponentModel_clique_lower {G : SimpleGraph V} (Δ k : ℕ)
    (h : HalfRangeComponentModel G Δ k) {D : Finset V} (hD : Dominates G D)
    (hcl : CliqueBound G k D) : Fintype.card V ≤ 2*D.card := by
  unfold HalfRangeComponentModel at h
  split_ifs at h with hn hk
  · exact halfComponentModel_dominating_lower Δ h hD
  · subst k
    exact cubicIndependentModel_clique_lower h hD hcl
  · exact criticalComponentModel_clique_lower k h hD hcl

/-- Restrict domination and clique-freeness, never the arbitrary property P.
Thus no hereditary or component-union closure of P is used. -/
theorem halfRange_models_global_clique_lower (G : SimpleGraph V) (Δ k : ℕ)
    (h : ∀ c : G.ConnectedComponent, HalfRangeComponentModel c.toSimpleGraph Δ k)
    {D : Finset V} (hD : Dominates G D) (hcl : CliqueBound G k D) :
    Fintype.card V ≤ 2*D.card := by
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  letI (c : G.ConnectedComponent) : Fintype c := Fintype.ofFinite _
  calc
    Fintype.card V = ∑ c : G.ConnectedComponent, Fintype.card c := (sum_component_card G).symm
    _ ≤ ∑ c : G.ConnectedComponent, 2*(componentSelection G c D).card := by
      apply sum_le_sum
      intro c _
      exact halfRangeComponentModel_clique_lower Δ k (h c)
        (dominates_componentSelection G c hD) (cliqueBound_componentSelection G c k hcl)
    _ = 2*D.card := by rw [← mul_sum,sum_componentSelection_card]

end DirectionA
