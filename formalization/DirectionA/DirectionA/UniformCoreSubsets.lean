import DirectionA.MatchingCoronaComponents

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem avoiding_subsets_eq (S E : Finset V) (r : ℕ) :
    (S.powersetCard r).filter (fun T => Disjoint T E) = (S \ E).powersetCard r := by
  classical
  ext T
  simp only [mem_filter, mem_powersetCard]
  constructor
  · rintro ⟨⟨hTS, hcard⟩, hdis⟩
    refine ⟨?_, hcard⟩
    intro x hx
    exact mem_sdiff.mpr ⟨hTS hx, fun he => disjoint_left.mp hdis hx he⟩
  · rintro ⟨hT, hcard⟩
    refine ⟨⟨hT.trans sdiff_subset, hcard⟩, disjoint_left.mpr ?_⟩
    intro x hx he
    exact (mem_sdiff.mp (hT hx)).2 he

noncomputable def uniformAvoidProbability (S E : Finset V) (r : ℕ) : ℝ := by
  classical exact (((S.powersetCard r).filter (fun T => Disjoint T E)).card : ℝ) / (S.powersetCard r).card

theorem uniformAvoidProbability_choose (S E : Finset V) (r : ℕ) :
    uniformAvoidProbability S E r = ((S \ E).card.choose r : ℝ) / (S.card.choose r : ℝ) := by
  classical simp only [uniformAvoidProbability, avoiding_subsets_eq, card_powersetCard]

theorem choose_avoid_one_ratio (m r : ℕ) (hm : 1 ≤ m) (hr : r ≤ m - 1) :
    (((m - 1).choose r : ℕ) : ℝ) / (m.choose r : ℝ) = ((m : ℝ) - r) / m := by
  have ht := Nat.choose_mul_succ_eq (m - 1) r
  rw [show m - 1 + 1 = m by omega] at ht
  have htR : ((m - 1).choose r : ℝ) * m = (m.choose r : ℝ) * ((m - r : ℕ) : ℝ) := by exact_mod_cast ht
  rw [Nat.cast_sub (by omega : r ≤ m)] at htR
  have hC : (m.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : r ≤ m)).ne'
  have hM : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  apply (div_eq_div_iff hC hM).mpr
  nlinarith

theorem choose_avoid_two_ratio (m r : ℕ) (hm : 2 ≤ m) (hr : r ≤ m - 2) :
    (((m - 2).choose r : ℕ) : ℝ) / (m.choose r : ℝ) =
      (((m : ℝ) - r) * ((m : ℝ) - r - 1)) / ((m : ℝ) * ((m : ℝ) - 1)) := by
  have ht₁ := Nat.choose_mul_succ_eq (m - 2) r
  have ht₂ := Nat.choose_mul_succ_eq (m - 1) r
  rw [show m - 2 + 1 = m - 1 by omega] at ht₁
  rw [show m - 1 + 1 = m by omega] at ht₂
  have h₁ : ((m - 2).choose r : ℝ) * ((m - 1 : ℕ) : ℝ) =
      ((m - 1).choose r : ℝ) * ((m - 1 - r : ℕ) : ℝ) := by exact_mod_cast ht₁
  have h₂ : ((m - 1).choose r : ℝ) * m =
      (m.choose r : ℝ) * ((m - r : ℕ) : ℝ) := by exact_mod_cast ht₂
  rw [Nat.cast_sub (by omega : r ≤ m - 1), Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h₁
  rw [Nat.cast_sub (by omega : r ≤ m)] at h₂
  have hC : (m.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : r ≤ m)).ne'
  have hM : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hM₁ : (m : ℝ) - 1 ≠ 0 := by
    have hh : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  apply (div_eq_div_iff hC (mul_ne_zero hM hM₁)).mpr
  have hp₁ := congrArg (fun x : ℝ => x * m) h₁
  have hp₂ := congrArg (fun x : ℝ => x * ((m : ℝ) - 1 - r)) h₂
  nlinarith

theorem uniformAvoidProbability_one (S : Finset V) {x : V} (hx : x ∈ S) (r : ℕ) (hr : r ≤ S.card - 1) :
    uniformAvoidProbability S {x} r = ((S.card : ℝ) - r) / S.card := by
  classical
  rw [uniformAvoidProbability_choose, sdiff_singleton_eq_erase, card_erase_of_mem hx]
  exact choose_avoid_one_ratio S.card r (card_pos.mpr ⟨x, hx⟩) hr

theorem uniformAvoidProbability_two (S : Finset V) {x y : V} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (r : ℕ) (hr : r ≤ S.card - 2) :
    uniformAvoidProbability S {x, y} r =
      (((S.card : ℝ) - r) * ((S.card : ℝ) - r - 1)) / ((S.card : ℝ) * ((S.card : ℝ) - 1)) := by
  classical
  have hpair : ({x, y} : Finset V) ⊆ S := insert_subset hx (singleton_subset_iff.mpr hy)
  have hcard : ({x, y} : Finset V).card = 2 := by simp [hxy]
  have hm : 2 ≤ S.card := by have hh := card_le_card hpair; omega
  rw [uniformAvoidProbability_choose, card_sdiff_of_subset hpair, hcard]
  exact choose_avoid_two_ratio S.card r hm hr

end DirectionA
