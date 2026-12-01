import DirectionA.PrefixMixture

namespace DirectionA
open Finset ForestBipartite DominationTransfer MeasureTheory
open scoped BigOperators Interval
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def adjacentPrefixAverage (f : Finset V → ℝ) (u v : V) : ℝ :=
  (∑ π : Orders V, adjacentPrefixStatistic f u v π) / Fintype.card (Orders V)

/-- Exact expectation under a uniformly chosen finite order. -/
theorem adjacentPrefixAverage_eq_beta (f : Finset V → ℝ) {u v : V} (huv : u ≠ v) :
    adjacentPrefixAverage f u v = (2 / (Fintype.card V : ℝ)) *
      ∑ S ∈ (prefixRemainder ∅ u v).powerset,
        betaMoment S.card ((prefixRemainder ∅ u v).card - S.card) * f S := by
  classical
  unfold adjacentPrefixAverage
  rw [sum_congr rfl (fun π _ => adjacent_prefix_partition f huv π), sum_comm, sum_div, mul_sum]
  apply sum_congr rfl
  intro S hS
  have hST := mem_powerset.mp hS
  have hu : u ∉ S := by
    intro hh
    have hh' := hST hh
    simp [prefixRemainder] at hh'
  have hv : v ∉ S := by
    intro hh
    have hh' := hST hh
    simp [prefixRemainder] at hh'
  have hp := unorderedPrefixProbability_eq_beta S hu hv huv
  unfold unorderedPrefixProbability at hp
  rw [card_union_of_disjoint (prefixOrders_disjoint S u v), Nat.cast_add,
    prefixRemainder_sdiff, card_sdiff_of_subset hST] at hp
  rw [sum_add_distrib, prefixWeight_sum, prefixWeight_sum]
  calc
    _ = (((prefixOrders S u v).card + (prefixOrders S v u).card : ℝ) /
        Fintype.card (Orders V)) * f S := by ring
    _ = _ := by rw [hp]; ring

noncomputable def prefixMixture (f : Finset V → ℝ) (T : Finset V) (t : ℝ) : ℝ :=
  ∑ S ∈ T.powerset, prefixKernel T S t * f S

theorem prefixMixture_integrable (f : Finset V → ℝ) (T : Finset V) :
    IntervalIntegrable (prefixMixture f T) volume 0 1 := by
  classical
  convert (IntervalIntegrable.sum T.powerset (fun S _ =>
    (betaKernel_integrable S.card (T.card - S.card)).mul_const (f S))) using 1
  funext t
  simp [prefixMixture, prefixKernel]

/-- This is an identity for the genuine real interval integral. -/
theorem prefixMixture_integral (f : Finset V → ℝ) (T : Finset V) :
    (∫ t : ℝ in 0..1, prefixMixture f T t) =
      ∑ S ∈ T.powerset, betaMoment S.card (T.card - S.card) * f S := by
  classical
  unfold prefixMixture
  have hi : ∀ S ∈ T.powerset,
      IntervalIntegrable (fun t => prefixKernel T S t * f S) volume 0 1 := by
    intro S _
    exact (betaKernel_integrable S.card (T.card - S.card)).mul_const (f S)
  rw [intervalIntegral.integral_finsetSum hi]
  apply sum_congr rfl
  intro S _
  rw [intervalIntegral.integral_mul_const, prefixKernel_integral]

/-- Uniform permutation expectation equals the Bernoulli-prefix mixture integral. -/
theorem adjacentPrefixAverage_eq_integral (f : Finset V → ℝ) {u v : V} (huv : u ≠ v) :
    adjacentPrefixAverage f u v = (2 / (Fintype.card V : ℝ)) *
      ∫ t : ℝ in 0..1, prefixMixture f (prefixRemainder ∅ u v) t := by
  rw [prefixMixture_integral, adjacentPrefixAverage_eq_beta f huv]

theorem adjacentPrefixAverage_one {u v : V} (huv : u ≠ v) :
    adjacentPrefixAverage (fun _ => 1) u v = 2 / (Fintype.card V : ℝ) := by
  rw [adjacentPrefixAverage_eq_beta _ huv]
  simp only [mul_one, beta_prefix_sum_one]

noncomputable def conditionalPrefixProbability (S : Finset V) (u v : V) : ℝ :=
  unorderedPrefixProbability S u v / adjacentPrefixAverage (fun _ => 1) u v

theorem conditionalPrefixProbability_eq_beta (S : Finset V) {u v : V}
    (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) :
    conditionalPrefixProbability S u v = betaMoment S.card (prefixRemainder S u v).card := by
  unfold conditionalPrefixProbability
  rw [adjacentPrefixAverage_one huv, unorderedPrefixProbability_eq_beta S hu hv huv]
  have hn : (Fintype.card V : ℝ) ≠ 0 := by
    have hh := prefixRemainder_card S hu hv huv
    exact_mod_cast (by omega : Fintype.card V ≠ 0)
  field_simp

/-- The conditional probability in the paper, for each particular prefix set. -/
theorem conditionalPrefixProbability_formula (S : Finset V) {u v : V}
    (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) :
    conditionalPrefixProbability S u v =
      1 / (((Fintype.card V : ℝ) - 1) * ((Fintype.card V - 2).choose S.card : ℝ)) := by
  rw [conditionalPrefixProbability_eq_beta S hu hv huv]
  have hh := prefixRemainder_card S hu hv huv
  have hR : (prefixRemainder S u v).card = (Fintype.card V - 2) - S.card := by omega
  rw [hR, betaMoment_inverse_choose _ _ (by omega)]
  rw [Nat.cast_sub (by omega : 2 ≤ Fintype.card V)]
  push_cast
  ring

end DirectionA
