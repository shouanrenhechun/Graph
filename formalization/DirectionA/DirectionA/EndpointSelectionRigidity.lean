import DirectionA.NoncriticalHalfClassification

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Only the two endpoints need positive weights and the degree threshold.
Other core vertices may have zero weights, as required at the critical boundary. -/
theorem selection_edge_rigidity_at (G : SimpleGraph V) (C : Finset V)
    (k : ℕ) (w : V → ℝ)
    (heq : beta C (DegenerateOn G k) (degenerate_empty G k) w =
      ∑ v ∈ C, w v * selectionProbability k (degreeIn G C v))
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) (hadj : G.Adj u v)
    (hwu : 0 < w u) (hwv : 0 < w v)
    (hdu : k + 1 ≤ degreeIn G C u) (hdv : k + 1 ≤ degreeIn G C v) :
    closedWithin G C u = closedWithin G C v ∧ w u = w v := by
  classical
  let A := (neighbors G C u).erase v
  let B := (neighbors G C v).erase u
  have hvN : v ∈ neighbors G C u := mem_filter.mpr ⟨hv, hadj⟩
  have huN : u ∈ neighbors G C v := mem_filter.mpr ⟨hu, hadj.symm⟩
  have hA : k ≤ A.card := by
    dsimp [A]; rw [card_erase_of_mem hvN]; exact Nat.le_sub_one_of_lt hdu
  have hB : k ≤ B.card := by
    dsimp [B]; rw [card_erase_of_mem huN]; exact Nat.le_sub_one_of_lt hdv
  have hends : ∀ x ∈ A ∪ B, x ≠ u ∧ x ≠ v := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨hxv,hxN⟩ := mem_erase.mp hx
      exact ⟨Ne.symm (mem_filter.mp hxN).2.ne,hxv⟩
    · obtain ⟨hxu,hxN⟩ := mem_erase.mp hx
      exact ⟨hxu,Ne.symm (mem_filter.mp hxN).2.ne⟩
  obtain ⟨hAB,hw⟩ := finite_threshold_rigidity A B k (w u) (w v) hwu hwv hA hB (by
    intro S hS
    have huS : u ∉ S := fun h => (hends u (hS h)).1 rfl
    have hvS : v ∉ S := fun h => (hends v (hS h)).2 rfl
    have he := prefix_exchange_equation G C k w heq hu hv hadj S huS hvS
    have hIA : A ∩ S = neighbors G C u ∩ S := by
      dsimp [A]; rw [erase_inter, erase_eq_of_notMem (by simp [hvS])]
    have hIB : B ∩ S = neighbors G C v ∩ S := by
      dsimp [B]; rw [erase_inter, erase_eq_of_notMem (by simp [huS])]
    rwa [hIA,hIB])
  refine ⟨?_,hw⟩
  have hNu : insert v A = neighbors G C u := insert_erase hvN
  have hNv : insert u B = neighbors G C v := insert_erase huN
  unfold closedWithin
  rw [← hNu,← hNv,hAB,insert_comm]

end DirectionA
