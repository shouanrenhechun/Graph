import DirectionA.PairingSquareComponent

namespace DirectionA
open Finset ForestBipartite DominationTransfer

theorem square_dominating_lower (D : Finset (Bool × Bool)) (hdom : Dominates squareGraph D) :
    2 ≤ D.card := by
  classical
  by_contra hn
  have hc : D.card = 0 ∨ D.card = 1 := by omega
  rcases hc with hc | hc
  · have he := card_eq_zero.mp hc
    subst D
    obtain ⟨w,hw,_⟩ := hdom (false,false) (by simp)
    simpa using hw
  · obtain ⟨p,hp⟩ := card_eq_one.mp hc
    subst D
    let q : Bool × Bool := (!p.1,!p.2)
    have hq : q ∉ ({p} : Finset (Bool × Bool)) := by
      rcases p with ⟨a,b⟩
      cases a <;> cases b <;> decide
    obtain ⟨w,hw,hwp⟩ := hdom q hq
    have he := mem_singleton.mp hw
    subst w
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> simp [squareGraph,q] at hwp

theorem square_gamma (k : ℕ) : gammaK squareGraph k = 2 := by
  classical
  let D : Finset (Bool × Bool) := {(false,false),(true,true)}
  have hdom : Dominates squareGraph D := by
    unfold Dominates
    dsimp [D, squareGraph]
    decide
  have hind : ∀ x ∈ D, ∀ y ∈ D, ¬ squareGraph.Adj x y := by
    dsimp [D, squareGraph]
    decide
  have hdeg : DegenerateOn squareGraph k D := by
    simpa using degenerate_union_independent (degenerate_empty squareGraph k) hind (by simp)
  have hu := gamma_le squareGraph (DegenerateOn squareGraph k)
    (exists_degenerate_dominating squareGraph k) hdom hdeg
  have hcard : D.card = 2 := by decide
  have hl : 2 ≤ gammaK squareGraph k := by
    obtain ⟨T,hT,_,he⟩ := gamma_spec squareGraph (DegenerateOn squareGraph k)
      (exists_degenerate_dominating squareGraph k)
    change T.card = gammaK squareGraph k at he
    exact he ▸ square_dominating_lower T hT
  change gammaK squareGraph k ≤ D.card at hu
  omega

theorem square_degree_and_no_isolates : MaxDegreeLE squareGraph 2 ∧ NoIsolates squareGraph := by
  classical
  have hu : (univ : Finset (Bool × Bool)) =
      {(false,false),(false,true),(true,false),(true,true)} := by
    ext ⟨a,b⟩
    cases a <;> cases b <;> simp
  constructor
  · rintro ⟨a,b⟩
    cases a <;> cases b <;>
      norm_num [degreeIn, neighbors, hu, squareGraph, Finset.filter_insert, Finset.filter_singleton]
  · rintro ⟨a,b⟩
    exact ⟨(!a,b), by cases a <;> cases b <;> simp [squareGraph]⟩

end DirectionA
