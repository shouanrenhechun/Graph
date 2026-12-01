import DirectionA.LeafPairingCorona

namespace DirectionA
open Finset ForestBipartite DominationTransfer
variable {V : Type*} [Fintype V] [DecidableEq V]

def pairing_on_component {G : SimpleGraph V} (M : PerfectPairing G) (u : V) :
    PerfectPairing (G.induce {z | G.Reachable u z}) where
  mate z := ⟨M.mate z.val, z.property.trans (M.adjacent z.val).reachable⟩
  involutive z := Subtype.ext (M.involutive z.val)
  adjacent z := M.adjacent z.val

def reachable_component_iso {G : SimpleGraph V} {u w : V} (huw : G.Reachable u w) :
    G.induce {z | G.Reachable w z} ≃g G.induce {z | G.Reachable u z} where
  toFun z := ⟨z.val, huw.trans z.property⟩
  invFun z := ⟨z.val, huw.symm.trans z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Structural necessity for a graph with no ordinary saving certificate.
Each actual reachable component has an explicit square or leaf-corona isomorphism. -/
theorem nonsaving_component_classification {G : SimpleGraph V} (M : PerfectPairing G)
    (hn : ∀ v, ¬ OrdinarySaving M v) (u : V) :
    Nonempty (squareGraph ≃g G.induce {z | G.Reachable u z}) ∨
    ∃ C : Finset {z // G.Reachable u z},
      Nonempty (leafCorona ((G.induce {z | G.Reachable u z}).induce
        (C : Set {z // G.Reachable u z})) ≃g G.induce {z | G.Reachable u z}) := by
  classical
  by_cases hs : ∃ w x, G.Reachable u w ∧ IsPairingSquare M w x
  · obtain ⟨w, x, huw, hsq⟩ := hs
    obtain ⟨e⟩ := pairingSquare_component_iso M hsq
    exact Or.inl ⟨e.trans (reachable_component_iso huw)⟩
  · right
    letI : Fintype {z // G.Reachable u z} := Fintype.ofFinite _
    let N := pairing_on_component M u
    apply leaf_pairing_corona_iso N
    intro z
    rcases nonsaving_pair_leaf_or_square M hn z.val with hl | hr | hsquare
    · left
      intro t hzt
      exact Subtype.ext (hl t.val hzt)
    · right
      intro t hzt
      apply Subtype.ext
      change t.val = M.mate (M.mate z.val)
      rw [M.involutive z.val]
      exact hr t.val hzt
    · obtain ⟨x,hx⟩ := hsquare
      exact (hs ⟨z.val,x,z.property,hx⟩).elim

theorem ordinary_half_component_classification {G : SimpleGraph V} (M : PerfectPairing G)
    (hhalf : ∀ D : Finset V, Dominates G D → Fintype.card V ≤ 2 * D.card) (u : V) :
    Nonempty (squareGraph ≃g G.induce {z | G.Reachable u z}) ∨
    ∃ C : Finset {z // G.Reachable u z},
      Nonempty (leafCorona ((G.induce {z | G.Reachable u z}).induce
        (C : Set {z // G.Reachable u z})) ≃g G.induce {z | G.Reachable u z}) :=
  nonsaving_component_classification M (ordinary_half_no_saving M hhalf) u

theorem half_noncritical_component_classification (G : SimpleGraph V) (Δ k : ℕ)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G Δ) (hhalf : Δ ≤ 2 * k + 2)
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ) / 2) (u : V) :
    Nonempty (squareGraph ≃g G.induce {z | G.Reachable u z}) ∨
    ∃ C : Finset {z // G.Reachable u z},
      Nonempty (leafCorona ((G.induce {z | G.Reachable u z}).induce
        (C : Set {z // G.Reachable u z})) ≃g G.induce {z | G.Reachable u z}) := by
  obtain ⟨M⟩ := half_noncritical_exists_pairing G Δ k hno hMax hhalf heq
  obtain ⟨K,hK⟩ := exists_least_edge_allocation G hno
  have hh := (half_noncritical_ordinary_minimum K hK Δ k hhalf hMax heq).2
  exact ordinary_half_component_classification M hh u

end DirectionA
