import DirectionA.RadiusDeletionBudget

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The original core component of u consists of good vertices and is complete.
Reachability refers to the original induced core graph, before deletion. -/
def CleanCoreAt (G : SimpleGraph V) (C S : Finset V) (u : C) : Prop :=
  (∀ x : C, (G.induce (C : Set V)).Reachable u x → x.val ∈ S) ∧
  (∀ x y : C, (G.induce (C : Set V)).Reachable u x →
    (G.induce (C : Set V)).Reachable u y → x ≠ y → G.Adj x.val y.val)

theorem star_twins_closed_member (G : SimpleGraph V) (C : Finset V) {u : V}
    (hstar : ∀ v ∈ neighbors G C u, closedWithin G C u = closedWithin G C v)
    {x : V} (hx : x ∈ closedWithin G C u) : closedWithin G C x = closedWithin G C u := by
  classical
  rcases mem_insert.mp hx with hxu | hx
  · subst x; rfl
  · exact (hstar x hx).symm

theorem star_twins_clique (G : SimpleGraph V) (C : Finset V) {u : V}
    (hstar : ∀ v ∈ neighbors G C u, closedWithin G C u = closedWithin G C v) :
    ∀ x ∈ closedWithin G C u, ∀ y ∈ closedWithin G C u, x ≠ y → G.Adj x y := by
  classical
  intro x hx y hy hxy
  rw [← star_twins_closed_member G C hstar hx] at hy
  rcases mem_insert.mp hy with hyx | hy
  · exact (hxy hyx.symm).elim
  · exact (mem_filter.mp hy).2

theorem star_twins_walk_closed (G : SimpleGraph V) (C : Finset V) {u : V}
    (hstar : ∀ v ∈ neighbors G C u, closedWithin G C u = closedWithin G C v)
    {x y : C} (p : (G.induce (C : Set V)).Walk x y)
    (hx : x.val ∈ closedWithin G C u) : y.val ∈ closedWithin G C u := by
  classical
  induction p with
  | nil => exact hx
  | @cons a b c hab p ih =>
    apply ih
    rw [← star_twins_closed_member G C hstar hx]
    exact mem_insert_of_mem (mem_filter.mpr ⟨b.property, hab⟩)

theorem star_twins_reachable_iff (G : SimpleGraph V) (C : Finset V) {u : V} (hu : u ∈ C)
    (hstar : ∀ v ∈ neighbors G C u, closedWithin G C u = closedWithin G C v) (x : C) :
    (G.induce (C : Set V)).Reachable ⟨u, hu⟩ x ↔ x.val ∈ closedWithin G C u := by
  classical
  constructor
  · rintro ⟨p⟩
    exact star_twins_walk_closed G C hstar p (mem_insert_self _ _)
  · intro hx
    rcases mem_insert.mp hx with hxu | hx
    · have he : (⟨u, hu⟩ : C) = x := Subtype.ext hxu.symm
      rw [← he]
    · exact SimpleGraph.Adj.reachable (G := G.induce (C : Set V)) (mem_filter.mp hx).2

theorem cleanCoreAt_of_star_twins (G : SimpleGraph V) (C S : Finset V) {u : V} (hu : u ∈ C)
    (hgood : closedWithin G C u ⊆ S)
    (hstar : ∀ v ∈ neighbors G C u, closedWithin G C u = closedWithin G C v) :
    CleanCoreAt G C S ⟨u, hu⟩ := by
  constructor
  · intro x hx
    exact hgood ((star_twins_reachable_iff G C hu hstar x).mp hx)
  · intro x y hx hy hxy
    have hx' := (star_twins_reachable_iff G C hu hstar x).mp hx
    have hy' := (star_twins_reachable_iff G C hu hstar y).mp hy
    exact star_twins_clique G C hstar x.val hx' y.val hy' (fun he => hxy (Subtype.ext he))

theorem nonclean_has_nontwin_neighbor (G : SimpleGraph V) (C S : Finset V) {u : V} (hu : u ∈ C)
    (hgood : closedWithin G C u ⊆ S) (hn : ¬ CleanCoreAt G C S ⟨u, hu⟩) :
    ∃ v ∈ neighbors G C u, closedWithin G C u ≠ closedWithin G C v := by
  classical
  by_contra hh
  apply hn
  apply cleanCoreAt_of_star_twins G C S hu hgood
  intro v hv
  by_contra hne
  exact hh ⟨v, hv, hne⟩

theorem cleanCoreAt_reachable (G : SimpleGraph V) (C S : Finset V) {u x : C}
    (hu : CleanCoreAt G C S u) (hx : (G.induce (C : Set V)).Reachable u x) : CleanCoreAt G C S x := by
  constructor
  · intro y hy
    exact hu.1 y (hx.trans hy)
  · intro y z hy hz hyz
    exact hu.2 y z (hx.trans hy) (hx.trans hz) hyz

noncomputable def nonCleanGood (G : SimpleGraph V) (C S : Finset V) : Finset V := by
  classical exact S.filter fun u => ¬ ∃ hu : u ∈ C, CleanCoreAt G C S ⟨u, hu⟩

end DirectionA
