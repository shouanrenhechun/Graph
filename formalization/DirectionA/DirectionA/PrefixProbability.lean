import DirectionA.PrefixOrders
import DirectionA.PrefixIntegrals
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace DirectionA
open Finset ForestBipartite DominationTransfer MeasureTheory
open scoped BigOperators Interval
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem orders_card_factorial : Fintype.card (Orders V) = (Fintype.card V).factorial := by
  change Fintype.card (V ≃ Fin (Fintype.card V)) = _
  exact Fintype.card_equiv (Fintype.equivFin V)

noncomputable def orderedPrefixProbability (S : Finset V) (u v : V) : ℝ :=
  (prefixOrders S u v).card / (Fintype.card (Orders V) : ℝ)

/-- The actual uniform-order probability of a prescribed ordered prefix
event equals its beta integral divided by the block order. -/
theorem orderedPrefixProbability_eq_beta (S : Finset V) {u v : V}
    (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) :
    orderedPrefixProbability S u v =
      betaMoment S.card (prefixRemainder S u v).card / (Fintype.card V : ℝ) := by
  unfold orderedPrefixProbability
  rw [prefixOrders_card S hu hv huv, orders_card_factorial, betaMoment_factorial]
  have hn : Fintype.card V = S.card + (prefixRemainder S u v).card + 2 := by
    have hh := prefixRemainder_card S hu hv huv
    omega
  rw [hn]
  have hfac : ((S.card + (prefixRemainder S u v).card + 2).factorial : ℝ) =
      ((S.card : ℝ) + (prefixRemainder S u v).card + 2) *
        (S.card + (prefixRemainder S u v).card + 1).factorial := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  push_cast
  rw [hfac]
  have hN : (0 : ℝ) < (S.card : ℝ) + (prefixRemainder S u v).card + 2 := by positivity
  have hF : ((S.card + (prefixRemainder S u v).card + 1).factorial : ℝ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  field_simp

theorem choose_mul_betaMoment (n s : ℕ) (hs : s ≤ n) :
    (n.choose s : ℝ) * betaMoment s (n - s) = 1 / ((n : ℝ) + 1) := by
  have hh := bernsteinMass_integral n s hs
  unfold bernsteinMass at hh
  rw [intervalIntegral.integral_const_mul] at hh
  exact hh

theorem betaMoment_inverse_choose (n s : ℕ) (hs : s ≤ n) :
    betaMoment s (n - s) = 1 / (((n : ℝ) + 1) * (n.choose s : ℝ)) := by
  have hh := choose_mul_betaMoment n s hs
  have hN : (n : ℝ) + 1 ≠ 0 := by positivity
  have hC : (n.choose s : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hs).ne'
  apply (eq_div_iff (mul_ne_zero hN hC)).mpr
  have he := (eq_div_iff hN).mp hh
  nlinarith

theorem orderedPrefixProbability_formula (S : Finset V) {u v : V}
    (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) :
    orderedPrefixProbability S u v =
      1 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) *
        ((Fintype.card V - 2).choose S.card : ℝ)) := by
  rw [orderedPrefixProbability_eq_beta S hu hv huv]
  have hn : Fintype.card V = S.card + (prefixRemainder S u v).card + 2 := by
    have hh := prefixRemainder_card S hu hv huv
    omega
  have hs : S.card ≤ Fintype.card V - 2 := by omega
  have hR : (prefixRemainder S u v).card = (Fintype.card V - 2) - S.card := by omega
  rw [hR, betaMoment_inverse_choose _ _ hs]
  have hcast : ((Fintype.card V - 2 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 2 :=
    Nat.cast_sub (by omega)
  rw [hcast]
  have hden : (Fintype.card V : ℝ) - 2 + 1 = (Fintype.card V : ℝ) - 1 := by ring
  rw [hden]
  have hn2 : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 2 ≤ Fintype.card V)
  have hN : (Fintype.card V : ℝ) ≠ 0 := by linarith
  have hM : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
  have hC : (((Fintype.card V - 2).choose S.card : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hs).ne'
  field_simp [hN, hM, hC]

theorem prefixRemainder_comm (S : Finset V) (u v : V) :
    prefixRemainder S u v = prefixRemainder S v u := by
  classical simp only [prefixRemainder, insert_comm]

theorem prefixOrders_disjoint (S : Finset V) (u v : V) :
    Disjoint (prefixOrders S u v) (prefixOrders S v u) := by
  classical
  apply disjoint_left.mpr
  intro π hp hq
  have hh := (mem_prefixOrders S u v π).mp hp
  have hi := (mem_prefixOrders S v u π).mp hq
  have h₁ := hh.1
  have h₂ := hi.2.1
  omega

noncomputable def unorderedPrefixProbability (S : Finset V) (u v : V) : ℝ :=
  ((prefixOrders S u v ∪ prefixOrders S v u).card : ℝ) / Fintype.card (Orders V)

theorem unorderedPrefixProbability_eq_beta (S : Finset V) {u v : V}
    (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) :
    unorderedPrefixProbability S u v =
      2 * betaMoment S.card (prefixRemainder S u v).card / (Fintype.card V : ℝ) := by
  classical
  have hh : unorderedPrefixProbability S u v =
      orderedPrefixProbability S u v + orderedPrefixProbability S v u := by
    unfold unorderedPrefixProbability orderedPrefixProbability
    rw [card_union_of_disjoint (prefixOrders_disjoint S u v), Nat.cast_add, add_div]
  rw [hh, orderedPrefixProbability_eq_beta S hu hv huv,
    orderedPrefixProbability_eq_beta S hv hu (Ne.symm huv), prefixRemainder_comm S v u]
  ring

noncomputable def prefixKernel (T S : Finset V) (t : ℝ) : ℝ :=
  t ^ S.card * (1 - t) ^ (T.card - S.card)

theorem prefixKernel_integral (T S : Finset V) :
    (∫ t : ℝ in 0..1, prefixKernel T S t) = betaMoment S.card (T.card - S.card) := rfl

/-- The mixture weights over all prefix subsets are normalized. -/
theorem beta_prefix_sum_one (T : Finset V) :
    (∑ S ∈ T.powerset, betaMoment S.card (T.card - S.card)) = 1 := by
  classical
  rw [Finset.sum_powerset]
  have hinner : ∀ j ∈ range (T.card + 1),
      (∑ S ∈ powersetCard j T, betaMoment S.card (T.card - S.card)) = 1 / ((T.card : ℝ) + 1) := by
    intro j hj
    have hj' : j ≤ T.card := by have hh := mem_range.mp hj; omega
    rw [sum_congr rfl (fun S hS => congrArg (fun n => betaMoment n (T.card - n)) (mem_powersetCard.mp hS).2)]
    simp only [sum_const, nsmul_eq_mul, card_powersetCard]
    exact choose_mul_betaMoment T.card j hj'
  rw [sum_congr rfl hinner]
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  exact mul_one_div_cancel (by positivity : (T.card : ℝ) + 1 ≠ 0)

end DirectionA
