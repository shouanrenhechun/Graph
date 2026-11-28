import DominationTransfer.Degeneracy
import ForestBipartite.WeightedForest

namespace DominationTransfer
open Finset ForestBipartite
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! Exact finite permutation counting for an arbitrary rank threshold. -/

noncomputable def rankHits (S : Finset V) (t : ℕ) (v : V) : ℝ := by
  classical
  exact ∑ π : Orders V, if before S (orderRank π) v < t then 1 else 0

theorem rankHits_equal (S : Finset V) (t : ℕ) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    rankHits S t x = rankHits S t y := by
  classical
  let τ := Equiv.swap x y
  have hτ : ∀ v, τ v ∈ S ↔ v ∈ S := by
    intro v
    by_cases hvx : v = x
    · subst v
      simp [τ, hx, hy]
    · by_cases hvy : v = y
      · subst v
        simp [τ, hx, hy]
      · simp [τ, Equiv.swap_apply_of_ne_of_ne hvx hvy]
  let e : Orders V ≃ Orders V := Equiv.equivCongr τ (Equiv.refl _)
  unfold rankHits
  calc
    (∑ π : Orders V, if before S (orderRank π) x < t then (1 : ℝ) else 0) =
        ∑ π : Orders V, if before S (orderRank (e π)) x < t then 1 else 0 :=
      (Equiv.sum_comp e _).symm
    _ = _ := by
      apply sum_congr rfl
      intro π hπ
      have he : orderRank (e π) = fun u => orderRank π (τ u) := by
        funext u
        simp [orderRank, e, τ]
      rw [he, before_transport S (orderRank π) τ hτ]
      simp [τ]

theorem rankHits_count (S : Finset V) (t : ℕ) (v : V) (hv : v ∈ S) :
    (S.card : ℝ) * rankHits S t v =
      (Fintype.card (Orders V) : ℝ) * (min t S.card : ℕ) := by
  classical
  calc
    (S.card : ℝ) * rankHits S t v = ∑ u ∈ S, rankHits S t u := by
      have he : ∀ u ∈ S, rankHits S t u = rankHits S t v := fun u hu => rankHits_equal S t hu hv
      calc
        (S.card : ℝ) * rankHits S t v = ∑ _u ∈ S, rankHits S t v := by simp
        _ = ∑ u ∈ S, rankHits S t u := sum_congr rfl fun u hu => (he u hu).symm
    _ = ∑ π : Orders V, ∑ u ∈ S,
        if before S (orderRank π) u < t then (1 : ℝ) else 0 := by
      unfold rankHits
      rw [sum_comm]
    _ = ∑ _π : Orders V, ((min t S.card : ℕ) : ℝ) := by
      apply sum_congr rfl
      intro π hπ
      have hc := card_first S (orderRank π) (orderRank_injective π) t
      simpa only [sum_boole] using congrArg (fun n : ℕ => (n : ℝ)) hc
    _ = _ := by simp


noncomputable def selectionProbability (k d : ℕ) : ℝ :=
  (min (k + 1) (d + 1) : ℕ) / (d + 1 : ℝ)

theorem before_closedWithin (G : SimpleGraph V) (C : Finset V) (rank : V → ℕ) (v : V) :
    before (closedWithin G C v) rank v = before (neighbors G C v) rank v := by
  classical
  simp only [before, closedWithin, filter_insert, lt_self_iff_false, if_false]

theorem rankHits_closedWithin (G : SimpleGraph V) (C : Finset V) (k : ℕ) (v : V) :
    rankHits (closedWithin G C v) (k + 1) v =
      (Fintype.card (Orders V) : ℝ) * selectionProbability k (degreeIn G C v) := by
  classical
  have hc := rankHits_count (closedWithin G C v) (k + 1) v (mem_insert_self _ _)
  rw [card_closedWithin] at hc
  unfold selectionProbability
  have hd : (degreeIn G C v : ℝ) + 1 ≠ 0 := by positivity
  rw [← mul_div_assoc]
  apply (eq_div_iff hd).mpr
  push_cast at hc
  push_cast
  nlinarith [hc]

/-- Paper Lemma 4.1 for every k, including k=0. No positivity assumption on
weights is needed until the subsequent maximal extension step. -/
theorem weighted_degenerate (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ) :
    ∃ F : Finset V, F ⊆ C ∧ DegenerateOn G k F ∧
      ∑ v ∈ C, w v * selectionProbability k (degreeIn G C v) ≤ ∑ v ∈ F, w v := by
  classical
  letI : Nonempty (Orders V) := ⟨Fintype.equivFin V⟩
  let F : Orders V → Finset V := fun π => C.filter fun v =>
    before (closedWithin G C v) (orderRank π) v < k + 1
  let W : Orders V → ℝ := fun π => ∑ v ∈ F π, w v
  obtain ⟨π, hπ, hmax⟩ := (univ : Finset (Orders V)).exists_max_image W univ_nonempty
  have hcert : OrderedOn G k (orderRank π) (F π) := by
    intro v hv
    have hb := (mem_filter.mp hv).2
    rw [before_closedWithin] at hb
    have hsub : (neighbors G (F π) v).filter (fun u => orderRank π u < orderRank π v) ⊆
        (neighbors G C v).filter (fun u => orderRank π u < orderRank π v) := by
      intro u hu
      obtain ⟨huF, hvu⟩ := mem_filter.mp (mem_filter.mp hu).1
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp huF).1, hvu⟩,
        (mem_filter.mp hu).2⟩
    have hb' : ((neighbors G C v).filter (fun u => orderRank π u < orderRank π v)).card ≤ k := by
      change before (neighbors G C v) (orderRank π) v ≤ k
      omega
    exact (card_le_card hsub).trans hb'
  have hexpect : (∑ σ : Orders V, W σ) =
      (Fintype.card (Orders V) : ℝ) *
        ∑ v ∈ C, w v * selectionProbability k (degreeIn G C v) := by
    calc
      (∑ σ : Orders V, W σ) = ∑ v ∈ C, ∑ σ : Orders V,
          if before (closedWithin G C v) (orderRank σ) v < k + 1 then w v else 0 := by
        simp only [W, F, sum_filter]
        rw [sum_comm]
      _ = ∑ v ∈ C, w v * rankHits (closedWithin G C v) (k + 1) v := by
        apply sum_congr rfl
        intro v hv
        unfold rankHits
        rw [mul_sum]
        apply sum_congr rfl
        intro σ hσ
        split_ifs <;> ring
      _ = _ := by
        simp_rw [rankHits_closedWithin]
        rw [mul_sum]
        apply sum_congr rfl
        intro v hv
        ring
  have hupper : (∑ σ : Orders V, W σ) ≤ (Fintype.card (Orders V) : ℝ) * W π := by
    calc
      (∑ σ : Orders V, W σ) ≤ ∑ _σ : Orders V, W π := sum_le_sum hmax
      _ = _ := by simp
  have hpos : (0 : ℝ) < Fintype.card (Orders V) := by
    exact_mod_cast Fintype.card_pos
  refine ⟨F π, filter_subset _ _, ordered_degenerate (orderRank_injective π) hcert, ?_⟩
  rw [hexpect] at hupper
  exact (mul_le_mul_iff_right₀ hpos).mp hupper

end DominationTransfer
