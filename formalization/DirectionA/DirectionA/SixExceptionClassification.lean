import DirectionA.SixBlockIsomorphism

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem six_dichotomy_iso (r : SixMatrix) : SmallSixDom r ∨
    ∃ t : Fin 4, Nonempty (sixException t ≃g sixGraph r) := by
  rcases six_matrix_dichotomy r with hs | he
  · exact Or.inl hs
  · obtain ⟨t,s,a,b,hrel⟩ := he
    let e : sixGraph r ≃g sixException t := {
      toEquiv := Equiv.ofBijective (sixRelabel s a b) (sixRelabel_bijective s a b)
      map_rel_iff' := by intro v w; exact (hrel v w).symm }
    exact Or.inr ⟨t,⟨e.symm⟩⟩

theorem critical_six_exception_iso {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G 3)
    (heq : (gammaK G 0 : ℝ) = (Fintype.card V : ℝ)/2) {u : V}
    (hu : u ∈ criticalPositiveCore K) :
    ∃ t : Fin 4, Nonempty (sixException t ≃g G.induce (fullBlock K u : Set V)) := by
  obtain ⟨r,⟨e⟩⟩ := critical_six_cross_iso K hK hMax heq hu
  rcases six_dichotomy_iso r with hs | he
  · obtain ⟨D,_,hc,hd,hind⟩ := hs
    have hdom := dominates_iso_image e hd
    have hi : ∀ x ∈ D.image e, ∀ y ∈ D.image e, ¬ G.Adj x.val y.val := by
      intro x hx y hy hxy
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
      exact hind p hp q hq (e.map_rel_iff.mp hxy)
    have hl := critical_six_independent_lower K hK hMax heq hu (D.image e) hdom hi
    rw [card_image_of_injective _ e.injective] at hl
    omega
  · obtain ⟨t,⟨f⟩⟩ := he
    exact ⟨t,⟨f.trans e⟩⟩

theorem critical_six_exception_reachable {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G 3)
    (heq : (gammaK G 0 : ℝ) = (Fintype.card V : ℝ)/2) {u : V}
    (hu : u ∈ criticalPositiveCore K) :
    ∃ t : Fin 4, Nonempty (sixException t ≃g G.induce {z | G.Reachable u z}) := by
  obtain ⟨t,⟨f⟩⟩ := critical_six_exception_iso K hK hMax heq hu
  let e : G.induce (fullBlock K u : Set V) ≃g G.induce {z | G.Reachable u z} := {
    toFun := fun z => ⟨z.val,(critical_fullBlock_reachable_iff K hK 0 hMax heq hu z.val).mpr z.property⟩
    invFun := fun z => ⟨z.val,(critical_fullBlock_reachable_iff K hK 0 hMax heq hu z.val).mp z.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_rel_iff' := Iff.rfl }
  exact ⟨t,⟨f.trans e⟩⟩

end DirectionA
