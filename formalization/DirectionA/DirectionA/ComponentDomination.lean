import DirectionA.DominationIso

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable local instance componentFintype (G : SimpleGraph V) :
    Fintype G.ConnectedComponent := Fintype.ofFinite _
noncomputable local instance componentVertexFintype (G : SimpleGraph V) (c : G.ConnectedComponent) :
    Fintype c := Fintype.ofFinite _

noncomputable def componentSelection (G : SimpleGraph V) (c : G.ConnectedComponent)
    (D : Finset V) : Finset c := univ.filter fun v => v.val ∈ D

theorem componentSelection_image (G : SimpleGraph V) (c : G.ConnectedComponent) (D : Finset V) :
    (componentSelection G c D).image Subtype.val = D.filter (fun v => G.connectedComponentMk v = c) := by
  ext v
  constructor
  · intro h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp hw).2, w.property⟩
  · intro h
    obtain ⟨hv,hc⟩ := mem_filter.mp h
    exact mem_image.mpr ⟨⟨v,hc⟩, mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩

theorem componentSelection_card (G : SimpleGraph V) (c : G.ConnectedComponent) (D : Finset V) :
    (componentSelection G c D).card = (D.filter (fun v => G.connectedComponentMk v = c)).card := by
  rw [← componentSelection_image, card_image_of_injective _ Subtype.val_injective]

theorem dominates_componentSelection (G : SimpleGraph V) (c : G.ConnectedComponent)
    {D : Finset V} (hD : Dominates G D) : Dominates c.toSimpleGraph (componentSelection G c D) := by
  intro v hv
  have hn : v.val ∉ D := by
    intro hh
    exact hv (mem_filter.mpr ⟨mem_univ _,hh⟩)
  obtain ⟨w,hw,hwv⟩ := hD v.val hn
  have hc : w ∈ c.supp := (c.mem_supp_congr_adj hwv).mpr v.property
  exact ⟨⟨w,hc⟩, mem_filter.mpr ⟨mem_univ _,hw⟩, hwv⟩

theorem degenerate_componentSelection (G : SimpleGraph V) (c : G.ConnectedComponent)
    (k : ℕ) {D : Finset V} (hD : DegenerateOn G k D) :
    DegenerateOn c.toSimpleGraph k (componentSelection G c D) := by
  intro T hT hne
  have hTD : T.image Subtype.val ⊆ D := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp (hT hw)).2
  obtain ⟨v,hv,hd⟩ := hD _ hTD (hne.image _)
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
  refine ⟨w,hw,?_⟩
  rw [← degreeIn_image c.toSimpleGraph G Subtype.val Subtype.val_injective
    (fun _ _ => Iff.rfl) T w]
  exact hd

theorem sum_componentSelection_card (G : SimpleGraph V) (D : Finset V) :
    (∑ c : G.ConnectedComponent, (componentSelection G c D).card) = D.card := by
  simp_rw [componentSelection_card]
  exact (card_eq_sum_card_fiberwise (f := G.connectedComponentMk)
    (s := D) (t := univ) (fun _ _ => mem_univ _)).symm

theorem sum_component_card (G : SimpleGraph V) :
    (∑ c : G.ConnectedComponent, Fintype.card c) = Fintype.card V := by
  have hh := sum_componentSelection_card G univ
  have he : ∀ c : G.ConnectedComponent, componentSelection G c univ = univ := by
    intro c; ext v; simp [componentSelection]
  simpa only [he, card_univ] using hh

/-- One direction of component additivity, sufficient to aggregate model lower bounds.
Every restriction is an actual dominating, k-degenerate set on the actual component. -/
theorem sum_component_gammaK_le (G : SimpleGraph V) (k : ℕ) :
    (∑ c : G.ConnectedComponent, gammaK c.toSimpleGraph k) ≤ gammaK G k := by
  obtain ⟨D,hd,hdeg,hc⟩ := gamma_spec G (DegenerateOn G k) (exists_degenerate_dominating G k)
  have hh : (∑ c : G.ConnectedComponent, gammaK c.toSimpleGraph k) ≤
      ∑ c : G.ConnectedComponent, (componentSelection G c D).card := by
    apply sum_le_sum
    intro c _
    exact gamma_le c.toSimpleGraph (DegenerateOn c.toSimpleGraph k)
      (exists_degenerate_dominating c.toSimpleGraph k) (dominates_componentSelection G c hd)
      (degenerate_componentSelection G c k hdeg)
  rw [sum_componentSelection_card, hc] at hh
  exact hh

theorem componentwise_half_lower (G : SimpleGraph V) (k : ℕ)
    (hhalf : ∀ c : G.ConnectedComponent, Fintype.card c ≤ 2 * gammaK c.toSimpleGraph k) :
    Fintype.card V ≤ 2 * gammaK G k := by
  calc
    Fintype.card V = ∑ c : G.ConnectedComponent, Fintype.card c := (sum_component_card G).symm
    _ ≤ ∑ c : G.ConnectedComponent, 2 * gammaK c.toSimpleGraph k := sum_le_sum fun c _ => hhalf c
    _ = 2 * ∑ c : G.ConnectedComponent, gammaK c.toSimpleGraph k := (mul_sum _ _ _).symm
    _ ≤ 2 * gammaK G k := Nat.mul_le_mul_left 2 (sum_component_gammaK_le G k)

end DirectionA
