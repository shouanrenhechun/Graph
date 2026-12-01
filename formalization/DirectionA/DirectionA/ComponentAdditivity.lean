import DirectionA.ComponentDomination
import DirectionA.OrdinaryDeficit

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] [DecidableEq V]
attribute [local instance] componentFintype componentVertexFintype

/-- Assemble actual sets on the actual connected components. -/
noncomputable def componentAssembly (G : SimpleGraph V)
    (A : (c : G.ConnectedComponent) → Finset c) : Finset V :=
  univ.biUnion fun c => (A c).image Subtype.val

theorem componentSelection_assembly (G : SimpleGraph V)
    (A : (c : G.ConnectedComponent) → Finset c) (c : G.ConnectedComponent) :
    componentSelection G c (componentAssembly G A) = A c := by
  ext v
  simp only [componentSelection,mem_filter,mem_univ,true_and]
  constructor
  · intro h
    obtain ⟨d,_,hd'⟩ := mem_biUnion.mp h
    obtain ⟨w,hw,he⟩ := mem_image.mp hd'
    have hd : d=c := w.property.symm.trans (by rw [he]; exact v.property)
    subst d
    have hv : w=v := Subtype.ext he
    simpa only [hv] using hw
  · intro hv
    exact mem_biUnion.mpr ⟨c,mem_univ _,mem_image.mpr ⟨v,hv,rfl⟩⟩

theorem componentAssembly_card (G : SimpleGraph V)
    (A : (c : G.ConnectedComponent) → Finset c) :
    (componentAssembly G A).card = ∑ c, (A c).card := by
  rw [← sum_componentSelection_card G (componentAssembly G A)]
  simp_rw [componentSelection_assembly]

theorem dominates_componentAssembly (G : SimpleGraph V)
    (A : (c : G.ConnectedComponent) → Finset c)
    (hA : ∀ c, Dominates c.toSimpleGraph (A c)) : Dominates G (componentAssembly G A) := by
  intro v hv
  let c := G.connectedComponentMk v
  let u : c := ⟨v,SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
  have hn : u ∉ A c := by
    intro hh
    exact hv (mem_biUnion.mpr ⟨c,mem_univ _,mem_image.mpr ⟨u,hh,rfl⟩⟩)
  obtain ⟨w,hw,hwv⟩ := hA c u hn
  exact ⟨w.val,mem_biUnion.mpr ⟨c,mem_univ _,mem_image.mpr ⟨w,hw,rfl⟩⟩,hwv⟩

theorem degreeIn_componentSelection (G : SimpleGraph V) (c : G.ConnectedComponent)
    (T : Finset V) (u : c) :
    degreeIn c.toSimpleGraph (componentSelection G c T) u = degreeIn G T u.val := by
  rw [← degreeIn_image c.toSimpleGraph G Subtype.val Subtype.val_injective
    (fun _ _ => Iff.rfl)]
  unfold degreeIn
  congr 1
  ext w
  simp only [neighbors,mem_filter]
  constructor
  · rintro ⟨hw,hadj⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact ⟨(mem_filter.mp hv).2,hadj⟩
  · rintro ⟨hw,hadj⟩
    have hc : w ∈ c.supp := (c.mem_supp_congr_adj hadj).mp u.property
    exact ⟨mem_image.mpr ⟨⟨w,hc⟩,mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩,hadj⟩

theorem degenerate_componentAssembly (G : SimpleGraph V) (k : ℕ)
    (A : (c : G.ConnectedComponent) → Finset c)
    (hA : ∀ c, DegenerateOn c.toSimpleGraph k (A c)) :
    DegenerateOn G k (componentAssembly G A) := by
  intro T hT hne
  obtain ⟨v,hv⟩ := hne
  let c := G.connectedComponentMk v
  have hsub : componentSelection G c T ⊆ A c := by
    rw [← componentSelection_assembly G A c]
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _,hT (mem_filter.mp hu).2⟩
  have hne' : (componentSelection G c T).Nonempty :=
    ⟨⟨v,SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩,mem_filter.mpr ⟨mem_univ _,hv⟩⟩
  obtain ⟨u,hu,hd⟩ := hA c _ hsub hne'
  exact ⟨u.val,(mem_filter.mp hu).2,by rwa [degreeIn_componentSelection] at hd⟩

/-- Full component additivity, including the previously missing upper direction. -/
theorem gammaK_eq_sum_components (G : SimpleGraph V) (k : ℕ) :
    gammaK G k = ∑ c : G.ConnectedComponent, gammaK c.toSimpleGraph k := by
  apply le_antisymm _ (sum_component_gammaK_le G k)
  have hex (c : G.ConnectedComponent) :=
    gamma_spec c.toSimpleGraph (DegenerateOn c.toSimpleGraph k) (exists_degenerate_dominating _ k)
  let A := fun c => Classical.choose (hex c)
  have hA := fun c => Classical.choose_spec (hex c)
  have hg := gamma_le G (DegenerateOn G k) (exists_degenerate_dominating G k)
    (dominates_componentAssembly G A (fun c => (hA c).1))
    (degenerate_componentAssembly G k A (fun c => (hA c).2.1))
  change gammaK G k ≤ (componentAssembly G A).card at hg
  rw [componentAssembly_card] at hg
  simpa only [show ∀ c, (A c).card = gammaK c.toSimpleGraph k from fun c => (hA c).2.2] using hg

theorem gammaOrd_eq_sum_components (G : SimpleGraph V) :
    gammaOrd G = ∑ c : G.ConnectedComponent, gammaOrd c.toSimpleGraph := by
  apply le_antisymm
  · have hex (c : G.ConnectedComponent) :=
      gamma_spec c.toSimpleGraph (fun _ => True) (exists_ordinary_dominating _)
    let A := fun c => Classical.choose (hex c)
    have hA := fun c => Classical.choose_spec (hex c)
    have hg := gamma_le G (fun _ => True) (exists_ordinary_dominating G)
      (dominates_componentAssembly G A (fun c => (hA c).1)) trivial
    change gammaOrd G ≤ (componentAssembly G A).card at hg
    rw [componentAssembly_card] at hg
    simpa only [show ∀ c, (A c).card = gammaOrd c.toSimpleGraph from fun c => (hA c).2.2] using hg
  · obtain ⟨D,hD,_,hc⟩ := gamma_spec G (fun _ => True) (exists_ordinary_dominating G)
    have hl : (∑ c : G.ConnectedComponent, gammaOrd c.toSimpleGraph) ≤
        ∑ c : G.ConnectedComponent, (componentSelection G c D).card := by
      apply sum_le_sum
      intro c _
      exact gamma_le _ (fun _ => True) (exists_ordinary_dominating _)
        (dominates_componentSelection G c hD) trivial
    rw [sum_componentSelection_card,hc] at hl
    exact hl

end DirectionA
