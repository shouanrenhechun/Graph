import DirectionA.OrdinarySaving

namespace DirectionA
open Finset ForestBipartite DominationTransfer
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The four actual vertices of an isolated square, with matching opposite
edges u--mate(u) and x--mate(x). The neighborhood clauses exclude escape edges. -/
def IsPairingSquare {G : SimpleGraph V} (M : PerfectPairing G) (u x : V) : Prop :=
  x ≠ u ∧ x ≠ M.mate u ∧
    (∀ z, G.Adj u z ↔ z = M.mate u ∨ z = x) ∧
    (∀ z, G.Adj (M.mate u) z ↔ z = u ∨ z = M.mate x) ∧
    (∀ z, G.Adj x z ↔ z = M.mate x ∨ z = u) ∧
    (∀ z, G.Adj (M.mate x) z ↔ z = x ∨ z = M.mate u)

theorem pairing_mate_outside {G : SimpleGraph V} (M : PerfectPairing G) {u x : V}
    (hxu : x ≠ u) (hxv : x ≠ M.mate u) :
    M.mate x ≠ u ∧ M.mate x ≠ M.mate u := by
  constructor
  · intro he
    have hh := congrArg M.mate he
    rw [M.involutive x] at hh
    exact hxv hh
  · exact fun he => hxu (M.involutive.injective he)

theorem nonsaving_neighbor_iff {G : SimpleGraph V} (M : PerfectPairing G) {u x : V}
    (hn : ¬ OrdinarySaving M u) (hxu : x ≠ u) (hxv : x ≠ M.mate u)
    (hux : G.Adj u x) (hvx : G.Adj (M.mate u) (M.mate x)) (z : V) :
    G.Adj u z ↔ z = M.mate u ∨ z = x := by
  have hout := pairing_mate_outside M hxu hxv
  constructor
  · intro huz
    by_cases hz : z = M.mate u
    · exact Or.inl hz
    · have he := nonsaving_cross_mates M hn huz.ne.symm hz hout.1 hout.2 huz hvx
      exact Or.inr (M.involutive.injective he)
  · rintro (rfl | rfl)
    · exact M.adjacent u
    · exact hux

theorem nonsaving_nonleaf_square {G : SimpleGraph V} (M : PerfectPairing G)
    (hn : ∀ v, ¬ OrdinarySaving M v) (u : V)
    (hleft : ∃ x, G.Adj u x ∧ x ≠ M.mate u)
    (hright : ∃ y, G.Adj (M.mate u) y ∧ y ≠ u) :
    ∃ x, IsPairingSquare M u x := by
  obtain ⟨x, hux, hxv⟩ := hleft
  obtain ⟨y, hvy, hyu⟩ := hright
  have hxu := hux.ne.symm
  have hyv := hvy.ne.symm
  have hxy := nonsaving_cross_mates M (hn u) hxu hxv hyu hyv hux hvy
  have hvx : G.Adj (M.mate u) (M.mate x) := hxy.symm ▸ hvy
  have hout := pairing_mate_outside M hxu hxv
  refine ⟨x, hxu, hxv, nonsaving_neighbor_iff M (hn u) hxu hxv hux hvx, ?_, ?_, ?_⟩
  · intro z
    have hh := nonsaving_neighbor_iff M (hn (M.mate u)) hout.2
      (by simpa only [M.involutive u] using hout.1) hvx
      (by simpa only [M.involutive u, M.involutive x] using hux) z
    simpa only [M.involutive u] using hh
  · intro z
    exact nonsaving_neighbor_iff M (hn x) hxu.symm hout.1.symm hux.symm hvx.symm z
  · intro z
    have hh := nonsaving_neighbor_iff M (hn (M.mate x)) hout.2.symm
      (by simpa only [M.involutive x] using hxv.symm) hvx.symm
      (by simpa only [M.involutive u, M.involutive x] using hux.symm) z
    simpa only [M.involutive x] using hh

theorem nonsaving_pair_leaf_or_square {G : SimpleGraph V} (M : PerfectPairing G)
    (hn : ∀ v, ¬ OrdinarySaving M v) (u : V) :
    (∀ z, G.Adj u z → z = M.mate u) ∨
    (∀ z, G.Adj (M.mate u) z → z = u) ∨ ∃ x, IsPairingSquare M u x := by
  by_cases hl : ∀ z, G.Adj u z → z = M.mate u
  · exact Or.inl hl
  · by_cases hr : ∀ z, G.Adj (M.mate u) z → z = u
    · exact Or.inr (Or.inl hr)
    · push Not at hl hr
      exact Or.inr (Or.inr (nonsaving_nonleaf_square M hn u hl hr))

end DirectionA
