import DirectionA.OptimalSetProducts

namespace DirectionA
open Finset ForestBipartite DominationTransfer

/-- The independent domination optima of the four-cycle are its two diagonals. -/
theorem actualKOptima_square_zero :
    actualKOptima squareGraph 0 =
      {{(false, false), (true, true)}, {(false, true), (true, false)}} := by
  apply Finset.ext
  intro D
  rw [mem_actualKOptima, square_gamma, degenerate_zero_iff_independent]
  unfold Dominates
  dsimp only [squareGraph]
  fin_cases D <;> decide

/-- Every pair dominates the four-cycle and induces a graph of degeneracy at most one. -/
theorem actualKOptima_square_of_one_le (k : ℕ) (hk : 1 ≤ k) :
    actualKOptima squareGraph k = (univ : Finset (Bool × Bool)).powersetCard 2 := by
  have hdom : ∀ D : Finset (Bool × Bool), D.card = 2 → Dominates squareGraph D := by
    unfold Dominates
    dsimp only [squareGraph]
    decide
  apply Finset.ext
  intro D
  simp only [mem_actualKOptima, square_gamma, mem_powersetCard, subset_univ, true_and]
  exact ⟨fun h => h.2.2, fun hc => ⟨hdom D hc,
    degenerate_of_card_le_succ squareGraph k D (by omega), hc⟩⟩

theorem card_actualKOptima_square_zero : (actualKOptima squareGraph 0).card = 2 := by
  rw [actualKOptima_square_zero]
  decide

theorem card_actualKOptima_square_of_one_le (k : ℕ) (hk : 1 ≤ k) :
    (actualKOptima squareGraph k).card = 6 := by
  rw [actualKOptima_square_of_one_le k hk]
  decide

end DirectionA
