import DirectionA.CriticalBlockSeparation

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem closed_induced_reachable_lift (G : SimpleGraph V) (S : Set V)
    (hclosed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) {u v : V}
    (hu : u ∈ S) (hreach : G.Reachable u v) :
    ∃ hv : v ∈ S, (G.induce S).Reachable ⟨u,hu⟩ ⟨v,hv⟩ := by
  obtain ⟨p⟩ := hreach
  have hw : ∀ {a b : V}, G.Walk a b → ∀ ha : a ∈ S,
      ∃ hb : b ∈ S, (G.induce S).Reachable ⟨a,ha⟩ ⟨b,hb⟩ := by
    intro a b q
    induction q with
    | nil => exact fun ha => ⟨ha,SimpleGraph.Reachable.refl _⟩
    | @cons a b c hab q ih =>
      intro ha
      have hb := hclosed a ha b hab
      obtain ⟨hc,hr⟩ := ih hb
      exact ⟨hc,(show (G.induce S).Adj ⟨a,ha⟩ ⟨b,hb⟩ from hab).reachable.trans hr⟩
  exact hw p hu

theorem closed_induced_reachable_iff (G : SimpleGraph V) (S : Set V)
    (hclosed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) (u v : S) :
    (G.induce S).Reachable u v ↔ G.Reachable u.val v.val := by
  constructor
  · intro h
    exact h.map (SimpleGraph.Hom.comap Subtype.val G)
  · intro h
    obtain ⟨_,hr⟩ := closed_induced_reachable_lift G S hclosed u.property h
    exact hr

noncomputable def closed_induced_component_iso (G : SimpleGraph V) (S : Set V)
    (hclosed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) (u : S) :
    (G.induce S).induce {z | (G.induce S).Reachable u z} ≃g G.induce {z | G.Reachable u.val z} where
  toFun z := ⟨z.val.val,(closed_induced_reachable_iff G S hclosed u z.val).mp z.property⟩
  invFun z :=
    let hp := closed_induced_reachable_lift G S hclosed u.property z.property
    ⟨⟨z.val,Classical.choose hp⟩,Classical.choose_spec hp⟩
  left_inv _ := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv _ := by apply Subtype.ext; rfl
  map_rel_iff' := Iff.rfl

theorem critical_zero_original_component_models {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2)
    (u : {x // x ∈ (criticalZeroVertices K : Set V)}) :
    HalfComponentModel (G.induce {z | G.Reachable u.val z}) (2*k+3) := by
  letI : Fintype {z : {x // x ∈ (criticalZeroVertices K : Set V)} |
    (G.induce (criticalZeroVertices K : Set V)).Reachable u z} := Fintype.ofFinite _
  letI : Fintype {z : V | G.Reachable u.val z} := Fintype.ofFinite _
  exact halfComponentModel_iso
    (closed_induced_component_iso G (criticalZeroVertices K : Set V)
      (critical_zero_no_escape K hK k hMax heq) u) (2*k+3)
    (critical_zero_component_models K hK k hMax heq u)

end DirectionA
