import DirectionA.OptimalSetProducts

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
attribute [local instance] componentFintype componentVertexFintype

theorem componentAssembly_selection (G : SimpleGraph V) (D : Finset V) :
    componentAssembly G (fun c => componentSelection G c D) = D := by
  ext v
  constructor
  · intro hv
    obtain ⟨c, _, hc⟩ := mem_biUnion.mp hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hc
    exact (mem_filter.mp hw).2
  · intro hv
    let c := G.connectedComponentMk v
    let w : c := ⟨v, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
    exact mem_biUnion.mpr ⟨c, mem_univ _, mem_image.mpr
      ⟨w, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩⟩

/-- A global optimum restricts to an optimum in every actual component. -/
theorem componentSelection_mem_actualKOptima {G : SimpleGraph V} {k : ℕ} {D : Finset V}
    (hD : D ∈ actualKOptima G k) (c : G.ConnectedComponent) :
    componentSelection G c D ∈ actualKOptima c.toSimpleGraph k := by
  obtain ⟨hd, hk, hc⟩ := mem_actualKOptima.mp hD
  have hle (d : G.ConnectedComponent) :
      gammaK d.toSimpleGraph k ≤ (componentSelection G d D).card :=
    gamma_le _ _ (exists_degenerate_dominating _ k) (dominates_componentSelection G d hd)
      (degenerate_componentSelection G d k hk)
  have he : (∑ d : G.ConnectedComponent, gammaK d.toSimpleGraph k) =
      ∑ d : G.ConnectedComponent, (componentSelection G d D).card := by
    rw [← gammaK_eq_sum_components, sum_componentSelection_card, hc]
  exact mem_actualKOptima.mpr ⟨dominates_componentSelection G c hd,
    degenerate_componentSelection G c k hk,
    ((sum_eq_sum_iff_of_le (fun d _ => hle d)).mp he c (mem_univ c)).symm⟩

theorem componentAssembly_mem_actualKOptima (G : SimpleGraph V) (k : ℕ)
    (A : (c : G.ConnectedComponent) → Finset c)
    (hA : ∀ c, A c ∈ actualKOptima c.toSimpleGraph k) :
    componentAssembly G A ∈ actualKOptima G k := by
  have h c := mem_actualKOptima.mp (hA c)
  refine mem_actualKOptima.mpr ⟨dominates_componentAssembly G A (fun c => (h c).1),
    degenerate_componentAssembly G k A (fun c => (h c).2.1), ?_⟩
  rw [componentAssembly_card, gammaK_eq_sum_components]
  exact sum_congr rfl fun c _ => (h c).2.2

theorem mem_actualKOptima_iff_components (G : SimpleGraph V) (k : ℕ) (D : Finset V) :
    D ∈ actualKOptima G k ↔
      ∀ c : G.ConnectedComponent, componentSelection G c D ∈ actualKOptima c.toSimpleGraph k := by
  refine ⟨componentSelection_mem_actualKOptima, fun h => ?_⟩
  simpa only [componentAssembly_selection] using
    componentAssembly_mem_actualKOptima G k (fun c => componentSelection G c D) h

/-- Component restriction and assembly identify global optima with independent local choices. -/
noncomputable def actualKOptimaComponentEquiv (G : SimpleGraph V) (k : ℕ) :
    ↥(actualKOptima G k) ≃ ((c : G.ConnectedComponent) → ↥(actualKOptima c.toSimpleGraph k)) where
  toFun D c := ⟨componentSelection G c D.val, componentSelection_mem_actualKOptima D.property c⟩
  invFun p := ⟨componentAssembly G (fun c => (p c).val),
    componentAssembly_mem_actualKOptima G k _ (fun c => (p c).property)⟩
  left_inv D := Subtype.ext (componentAssembly_selection G D.val)
  right_inv p := funext fun c => Subtype.ext (componentSelection_assembly G _ c)

theorem card_actualKOptima_eq_prod_components (G : SimpleGraph V) (k : ℕ) :
    (actualKOptima G k).card =
      ∏ c : G.ConnectedComponent, (actualKOptima c.toSimpleGraph k).card := by
  simpa only [Fintype.card_pi, Fintype.card_coe] using Fintype.card_congr (actualKOptimaComponentEquiv G k)

theorem image_mem_actualKOptima_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {k : ℕ} {D : Finset V} (hD : D ∈ actualKOptima G k) :
    D.image e ∈ actualKOptima H k := by
  obtain ⟨hd, hk, hc⟩ := mem_actualKOptima.mp hD
  refine mem_actualKOptima.mpr ⟨dominates_iso_image e hd,
    degenerate_image G H e e.injective (fun _ _ => e.map_rel_iff) k D hk, ?_⟩
  rw [card_image_of_injective _ e.injective, hc, gammaK_iso e]

noncomputable def actualKOptimaIsoEquiv {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : ↥(actualKOptima G k) ≃ ↥(actualKOptima H k) where
  toFun D := ⟨D.val.image e, image_mem_actualKOptima_of_iso e D.property⟩
  invFun E := ⟨E.val.image e.symm, image_mem_actualKOptima_of_iso e.symm E.property⟩
  left_inv D := by
    apply Subtype.ext
    change (D.val.image e).image e.symm = D.val
    simp only [image_image, Function.comp_def, e.symm_apply_apply, image_id']
  right_inv E := by
    apply Subtype.ext
    change (E.val.image e.symm).image e = E.val
    simp only [image_image, Function.comp_def, e.apply_symm_apply, image_id']

theorem card_actualKOptima_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (k : ℕ) : (actualKOptima G k).card = (actualKOptima H k).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (actualKOptimaIsoEquiv e k)

/-- Local corona parameters may differ across the components. -/
theorem card_actualKOptima_corona_components (G : SimpleGraph V) (k : ℕ)
    (m a : G.ConnectedComponent → ℕ) (hm : ∀ c, k + 1 ≤ m c) (ha : ∀ c, 2 ≤ a c)
    (hiso : ∀ c, Nonempty (corona (m c) (a c) ≃g c.toSimpleGraph)) :
    (actualKOptima G k).card = ∏ c, Nat.choose (m c) (k + 1) := by
  rw [card_actualKOptima_eq_prod_components]
  apply prod_congr rfl
  intro c _
  obtain ⟨e⟩ := hiso c
  rw [← card_actualKOptima_iso e]
  exact number_of_actual_corona_optima (m c) (a c) k (hm c) (ha c)

/-- Equality in the large-degree regime supplies the corona models and the global count. -/
theorem equality_actualKOptima_corona_product (G : SimpleGraph V) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hMax : MaxDegreeLE G Δ) (hn : NoIsolates G)
    (he : deficit G Δ k = 0) :
    ∃ m a : G.ConnectedComponent → ℕ,
      (∀ c, a c ∈ optimalParameters Δ k ∧ m c + a c = Δ + 1 ∧
        Nonempty (corona (m c) (a c) ≃g c.toSimpleGraph)) ∧
      (actualKOptima G k).card = ∏ c, Nat.choose (m c) (k + 1) := by
  have hmodel := (equality_iff_optimal_corona_components G Δ k hlarge hMax).mp ⟨hn, he⟩
  change ∀ c : G.ConnectedComponent, ∃ m a : ℕ, _ at hmodel
  choose m a hopt hadd hiso using hmodel
  refine ⟨m, a, fun c => ⟨hopt c, hadd c, hiso c⟩,
    card_actualKOptima_corona_components G k m a (fun c => ?_) (fun c => ?_) hiso⟩
  · have hb := (optimal_parameter_bounds Δ k (a c) hlarge (hopt c)).2
    have hsum := hadd c
    omega
  · exact (optimal_parameter_bounds Δ k (a c) hlarge (hopt c)).1

end DirectionA
