import DirectionA.ExtremalDeletionDistance
import DirectionA.ComponentAdditivity
import DirectionA.CoronaComponents
import DirectionA.EqualityModels

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
attribute [local instance] componentFintype componentVertexFintype

/-- An actual optimal corona component; the predicate contains only
parameters and graph isomorphisms, with no domination-number equality. -/
def OptimalCoronaComponentModel (G : SimpleGraph V) (Δ k : ℕ) : Prop :=
  ∃ m a : ℕ, a ∈ optimalParameters Δ k ∧ m+a=Δ+1 ∧ Nonempty (corona m a ≃g G)

theorem optimalCoronaComponentModel_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (Δ k : ℕ) (h : OptimalCoronaComponentModel G Δ k) :
    OptimalCoronaComponentModel H Δ k := by
  obtain ⟨m,a,ha,hm,⟨f⟩⟩ := h
  exact ⟨m,a,ha,hm,⟨f.trans e⟩⟩

theorem optimalCoronaComponentModel_no_isolates {G : SimpleGraph V} (Δ k : ℕ)
    (hlarge : 2*k+4≤Δ) (h : OptimalCoronaComponentModel G Δ k) : NoIsolates G := by
  obtain ⟨m,a,ha,_,⟨e⟩⟩ := h
  have hab := optimal_parameter_bounds Δ k a hlarge ha
  exact (noIsolates_iso_iff e).mp (corona_no_isolates m a (by omega))

theorem optimalCoronaComponentModel_deficit {G : SimpleGraph V} (Δ k : ℕ)
    (hlarge : 2*k+4≤Δ) (h : OptimalCoronaComponentModel G Δ k) : deficit G Δ k=0 := by
  obtain ⟨m,a,ha,hm,⟨e⟩⟩ := h
  have hab := optimal_parameter_bounds Δ k a hlarge ha
  have he : m=Δ-a+1 := by omega
  rw [← deficit_iso e,he]
  exact optimal_corona_equality Δ k a hlarge ha

theorem deficit_eq_sum_components (G : SimpleGraph V) (Δ k : ℕ) :
    deficit G Δ k = ∑ c : G.ConnectedComponent, deficit c.toSimpleGraph Δ k := by
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  letI (c : G.ConnectedComponent) : Fintype c := Fintype.ofFinite _
  unfold deficit
  rw [gammaK_eq_sum_components,← sum_component_card G]
  push_cast
  rw [mul_sum,← sum_sub_distrib]

theorem equality_optimal_corona_models (G : SimpleGraph V) (Δ k : ℕ)
    (hlarge : 2*k+4≤Δ) (hMax : MaxDegreeLE G Δ) (hn : NoIsolates G)
    (he : deficit G Δ k=0) :
    ∀ u : V, OptimalCoronaComponentModel (G.induce {y | G.Reachable u y}) Δ k := by
  obtain ⟨K⟩ := exists_allocation G hn
  intro x
  obtain ⟨u,hu,_,ha,hm,hr,⟨e⟩⟩ := every_vertex_in_corona_component K Δ k hlarge hMax he x
  let f : G.induce (fullBlock K u : Set V) ≃g G.induce {y | G.Reachable x y} :=
    { toFun := fun v => ⟨v.val,(hr v.val).mpr v.property⟩
      invFun := fun v => ⟨v.val,(hr v.val).mp v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by intros; rfl }
  exact ⟨_,_,ha,hm,⟨e.trans f⟩⟩

/-- Complete A2.5.1 in terms of externally supplied actual component
isomorphisms. The converse constructs no allocation certificate as input. -/
theorem equality_iff_optimal_corona_components (G : SimpleGraph V) (Δ k : ℕ)
    (hlarge : 2*k+4≤Δ) (hMax : MaxDegreeLE G Δ) :
    (NoIsolates G ∧ deficit G Δ k=0) ↔
      ∀ c : G.ConnectedComponent, OptimalCoronaComponentModel c.toSimpleGraph Δ k := by
  letI : Fintype G.ConnectedComponent := Fintype.ofFinite _
  letI (c : G.ConnectedComponent) : Fintype c := Fintype.ofFinite _
  constructor
  · rintro ⟨hn,he⟩ c
    obtain ⟨u,hu⟩ := c.nonempty_supp
    exact optimalCoronaComponentModel_iso (component_root_iso c u hu) Δ k
      (equality_optimal_corona_models G Δ k hlarge hMax hn he u)
  · intro h
    constructor
    · intro u
      let c := G.connectedComponentMk u
      obtain ⟨w,hw⟩ := optimalCoronaComponentModel_no_isolates Δ k hlarge (h c)
        ⟨u,SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩
      exact ⟨w.val,hw⟩
    · rw [deficit_eq_sum_components]
      exact sum_eq_zero fun c _ => optimalCoronaComponentModel_deficit Δ k hlarge (h c)

theorem extremalAfterDeletion_iff_optimal_corona_models (G : SimpleGraph V) (X : Finset V)
    (Δ k : ℕ) (hlarge : 2*k+4≤Δ) (hMax : MaxDegreeLE G Δ) :
    ExtremalAfterDeletion G X Δ k ↔
      ∀ c : (G.induce {v | v ∉ X}).ConnectedComponent,
        OptimalCoronaComponentModel c.toSimpleGraph Δ k :=
  equality_iff_optimal_corona_components _ Δ k hlarge (maxDegree_induce _ Δ hMax)

theorem extremalDeletionDistance_corona_model_spec (G : SimpleGraph V) (Δ k : ℕ)
    (hlarge : 2*k+4≤Δ) (hMax : MaxDegreeLE G Δ) :
    ∃ X : Finset V, X.card=extremalDeletionDistance G Δ k ∧
      (∀ c : (G.induce {v | v ∉ X}).ConnectedComponent,
        OptimalCoronaComponentModel c.toSimpleGraph Δ k) ∧
      ∀ Y : Finset V,
        (∀ c : (G.induce {v | v ∉ Y}).ConnectedComponent,
          OptimalCoronaComponentModel c.toSimpleGraph Δ k) → extremalDeletionDistance G Δ k≤Y.card := by
  obtain ⟨X,hX,hc⟩ := extremalDeletionDistance_spec G Δ k
  refine ⟨X,hc,(extremalAfterDeletion_iff_optimal_corona_models G X Δ k hlarge hMax).mp hX,?_⟩
  intro Y hY
  exact extremalDeletionDistance_le G Y Δ k
    ((extremalAfterDeletion_iff_optimal_corona_models G Y Δ k hlarge hMax).mpr hY)

end DirectionA
