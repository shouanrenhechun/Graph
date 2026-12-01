import DirectionA.DegenerateDisjointSum
import DirectionA.CoronaEqualityComponents
import Mathlib.Data.Fintype.BigOperators

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
attribute [local instance] componentFintype componentVertexFintype

/-- All minimum-cardinality dominating sets inducing a k-degenerate graph. -/
noncomputable def actualKOptima (G : SimpleGraph V) (k : ℕ) : Finset (Finset V) :=
  univ.powerset.filter fun D => Dominates G D ∧ DegenerateOn G k D ∧ D.card = gammaK G k

theorem mem_actualKOptima {G : SimpleGraph V} {k : ℕ} {D : Finset V} :
    D ∈ actualKOptima G k ↔ Dominates G D ∧ DegenerateOn G k D ∧ D.card = gammaK G k := by
  simp [actualKOptima]

theorem mem_actualKOptima_disjoint_sum_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (k : ℕ) (D : Finset (V ⊕ W)) :
    D ∈ actualKOptima (G ⊕g H) k ↔ D.toLeft ∈ actualKOptima G k ∧
      D.toRight ∈ actualKOptima H k := by
  simp only [mem_actualKOptima, gammaK_disjoint_sum, degenerate_disjoint_sum_iff]
  have hs := card_toLeft_add_card_toRight (u := D)
  constructor
  · rintro ⟨hD, ⟨hdL, hdR⟩, hc⟩
    have hL := dominates_disjoint_sum_left hD
    have hR := dominates_disjoint_sum_right hD
    have hl : gammaK G k ≤ D.toLeft.card :=
      gamma_le G _ (exists_degenerate_dominating G k) hL hdL
    have hr : gammaK H k ≤ D.toRight.card :=
      gamma_le H _ (exists_degenerate_dominating H k) hR hdR
    exact ⟨⟨hL, hdL, by omega⟩, ⟨hR, hdR, by omega⟩⟩
  · rintro ⟨⟨hL, hdL, hcL⟩, ⟨hR, hdR, hcR⟩⟩
    exact ⟨by simpa only [toLeft_disjSum_toRight] using dominates_disjoint_sum hL hR,
      ⟨hdL, hdR⟩, by omega⟩

/-- Restriction to the two summands, with inverse given by tagged union. -/
noncomputable def actualKOptimaDisjointSumEquiv (G : SimpleGraph V) (H : SimpleGraph W)
    (k : ℕ) : ↥(actualKOptima (G ⊕g H) k) ≃ ↥(actualKOptima G k) × ↥(actualKOptima H k) where
  toFun D :=
    let h := (mem_actualKOptima_disjoint_sum_iff G H k D.val).mp D.property
    (⟨D.val.toLeft, h.1⟩, ⟨D.val.toRight, h.2⟩)
  invFun p := ⟨p.1.val.disjSum p.2.val, (mem_actualKOptima_disjoint_sum_iff G H k _).mpr
    (by simpa only [toLeft_disjSum, toRight_disjSum] using And.intro p.1.property p.2.property)⟩
  left_inv _ := Subtype.ext toLeft_disjSum_toRight
  right_inv p := Prod.ext (Subtype.ext toLeft_disjSum) (Subtype.ext toRight_disjSum)

theorem card_actualKOptima_disjoint_sum (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    (actualKOptima (G ⊕g H) k).card = (actualKOptima G k).card * (actualKOptima H k).card := by
  simpa using Fintype.card_congr (actualKOptimaDisjointSumEquiv G H k)

end DirectionA
