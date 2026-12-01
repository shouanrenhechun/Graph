import DirectionA.PrefixBernoulli
import DirectionA.SwitchGain

namespace DirectionA
open Finset ForestBipartite DominationTransfer MeasureTheory
open scoped BigOperators Interval
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def thresholdDifference (A B : Finset V) (k : ℕ) (a b : ℝ) (S : Finset V) : ℝ :=
  (if (S ∩ A).card = k then a else 0) - (if (S ∩ B).card = k then b else 0)

noncomputable def switchEvent (k n : ℕ) : ℝ :=
  (if n = k then 1 else 0) + (if n + 1 = k then 1 else 0)

theorem switchEvent_zero (n : ℕ) : switchEvent 0 n = if n = 0 then 1 else 0 := by
  simp [switchEvent]

theorem switchEvent_pos (k n : ℕ) (hk : k ≠ 0) :
    switchEvent k n = (if n = k then 1 else 0) + (if n = k - 1 then 1 else 0) := by
  have he : n + 1 = k ↔ n = k - 1 := by omega
  simp only [switchEvent, he]

theorem thresholdDifference_coordinate (A B S : Finset V) {x : V}
    (hxA : x ∈ A) (hxB : x ∉ B) (hxS : x ∉ S) (k : ℕ) (a b : ℝ) :
    thresholdDifference A B k a b S - thresholdDifference A B k a b (insert x S) =
      (if (S ∩ A).card = k then a else 0) -
        (if (S ∩ A).card + 1 = k then a else 0) := by
  have hxI : x ∉ S ∩ A := by simp [hxS]
  unfold thresholdDifference
  rw [insert_inter_of_mem hxA, card_insert_of_notMem hxI, insert_inter_of_notMem hxB]
  ring

/-- The two disjoint threshold events are retained, including the k=0 boundary. -/
theorem threshold_coordinate_abs_lower (A B S : Finset V) {x : V}
    (hxA : x ∈ A) (hxB : x ∉ B) (hxS : x ∉ S) (k : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    a * t * (1 - t) * switchEvent k (S ∩ A).card ≤
      (1 - t) * |thresholdDifference A B k a b S| +
        t * |thresholdDifference A B k a b (insert x S)| := by
  have hh := two_point_abs_beta (a := thresholdDifference A B k a b S)
    (b := thresholdDifference A B k a b (insert x S)) ht0 ht1
  rw [thresholdDifference_coordinate A B S hxA hxB hxS] at hh
  by_cases hn : (S ∩ A).card = k
  · have hn' : (S ∩ A).card + 1 ≠ k := by omega
    simpa [switchEvent, hn, hn', abs_of_nonneg ha, mul_comm, mul_left_comm, mul_assoc] using hh
  · by_cases hn' : (S ∩ A).card + 1 = k
    · simpa [switchEvent, hn, hn', abs_of_nonneg ha, mul_comm, mul_left_comm, mul_assoc] using hh
    · simp only [switchEvent, ite_eq_right hn, ite_eq_right hn', zero_add, mul_zero]
      positivity

theorem inter_erase_of_notMem (S A : Finset V) {x : V} (hx : x ∉ S) :
    S ∩ A.erase x = S ∩ A := by
  classical
  ext y
  by_cases hy : y = x
  · subst y; simp [hx]
  · simp [hy]

theorem prefixMixture_switchEvent (T A : Finset V) (hA : A ⊆ T) (k : ℕ) (t : ℝ) :
    prefixMixture (fun S => switchEvent k (S ∩ A).card) T t =
      bernsteinMass A.card k t + if k = 0 then 0 else bernsteinMass A.card (k - 1) t := by
  classical
  by_cases hk : k = 0
  · subst k
    rw [if_pos rfl, add_zero]
    simpa only [switchEvent_zero] using prefixMixture_inter_card_event T A hA 0 t
  · simp only [switchEvent_pos k _ hk, prefixMixture_add,
      prefixMixture_inter_card_event T A hA, ite_eq_right hk]

/-- Finite summation over all other coordinates proves the graph-independent
private-coordinate lower bound. No probabilistic independence is assumed. -/
theorem threshold_mixture_lower (T A B : Finset V) (hA : A ⊆ T) {x : V}
    (hxA : x ∈ A) (hxB : x ∉ B) (k : ℕ) (a b : ℝ) (ha : 0 ≤ a)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    a * t * (1 - t) * (bernsteinMass (A.card - 1) k t +
      if k = 0 then 0 else bernsteinMass (A.card - 1) (k - 1) t) ≤
      prefixMixture (fun S => |thresholdDifference A B k a b S|) T t := by
  classical
  let R := T.erase x
  let f := fun S => |thresholdDifference A B k a b S|
  have hxT : x ∈ T := hA hxA
  have hAR : A.erase x ⊆ R := erase_subset_erase x hA
  have hh := prefixMixture_mono
    (fun S => a * t * (1 - t) * switchEvent k (S ∩ A.erase x).card)
    (fun S => (1 - t) * f S + t * f (insert x S)) R ht0 ht1 (by
      intro S hS
      have hxS : x ∉ S := notMem_mono hS (notMem_erase x T)
      rw [inter_erase_of_notMem S A hxS]
      exact threshold_coordinate_abs_lower A B S hxA hxB hxS k a b ha ht0 ht1)
  rw [prefixMixture_const_mul, prefixMixture_switchEvent R (A.erase x) hAR,
    card_erase_of_mem hxA, prefixMixture_add, prefixMixture_const_mul,
    prefixMixture_const_mul] at hh
  have hsplit := prefixMixture_insert f R (notMem_erase x T) t
  rw [show insert x R = T from insert_erase hxT] at hsplit
  rw [← hsplit] at hh
  exact hh

end DirectionA
