import DirectionA.PrefixExpectation

namespace DirectionA
open Finset ForestBipartite DominationTransfer MeasureTheory
open scoped BigOperators Interval
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem prefixKernel_nonneg (T S : Finset V) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ prefixKernel T S t := by
  unfold prefixKernel
  positivity

theorem prefixMixture_congr (f g : Finset V → ℝ) (T : Finset V) (t : ℝ)
    (h : ∀ S ⊆ T, f S = g S) : prefixMixture f T t = prefixMixture g T t := by
  classical
  exact sum_congr rfl (fun S hS => congrArg (fun a => prefixKernel T S t * a) (h S (mem_powerset.mp hS)))

theorem prefixMixture_mono (f g : Finset V → ℝ) (T : Finset V) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h : ∀ S ⊆ T, f S ≤ g S) :
    prefixMixture f T t ≤ prefixMixture g T t := by
  classical
  exact sum_le_sum (fun S hS => mul_le_mul_of_nonneg_left
    (h S (mem_powerset.mp hS)) (prefixKernel_nonneg T S ht0 ht1))

theorem prefixMixture_add (f g : Finset V → ℝ) (T : Finset V) (t : ℝ) :
    prefixMixture (fun S => f S + g S) T t = prefixMixture f T t + prefixMixture g T t := by
  classical simp only [prefixMixture, mul_add, sum_add_distrib]

theorem prefixMixture_const_mul (c : ℝ) (f : Finset V → ℝ) (T : Finset V) (t : ℝ) :
    prefixMixture (fun S => c * f S) T t = c * prefixMixture f T t := by
  classical
  unfold prefixMixture
  rw [mul_sum]
  apply sum_congr rfl
  intro S _
  ring

theorem prefixKernel_insert_absent (T S : Finset V) {x : V} (hx : x ∉ T) (hS : S ⊆ T) (t : ℝ) :
    prefixKernel (insert x T) S t = (1 - t) * prefixKernel T S t := by
  unfold prefixKernel
  rw [card_insert_of_notMem hx]
  have hc := card_le_card hS
  have he : T.card + 1 - S.card = (T.card - S.card) + 1 := by omega
  rw [he, pow_succ]
  ring

theorem prefixKernel_insert_present (T S : Finset V) {x : V} (hx : x ∉ T) (hS : S ⊆ T) (t : ℝ) :
    prefixKernel (insert x T) (insert x S) t = t * prefixKernel T S t := by
  have hxS : x ∉ S := notMem_mono hS hx
  unfold prefixKernel
  rw [card_insert_of_notMem hx, card_insert_of_notMem hxS]
  simp only [Nat.add_sub_add_right, pow_succ]
  ring

/-- Split a genuine Bernoulli subset mixture by one coordinate. -/
theorem prefixMixture_insert (f : Finset V → ℝ) (T : Finset V) {x : V} (hx : x ∉ T) (t : ℝ) :
    prefixMixture f (insert x T) t =
      (1 - t) * prefixMixture f T t + t * prefixMixture (fun S => f (insert x S)) T t := by
  classical
  unfold prefixMixture
  rw [sum_powerset_insert hx]
  rw [mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl
    intro S hS
    rw [prefixKernel_insert_absent T S hx (mem_powerset.mp hS)]
    ring
  · apply sum_congr rfl
    intro S hS
    rw [prefixKernel_insert_present T S hx (mem_powerset.mp hS)]
    ring

theorem prefixMixture_one (T : Finset V) (t : ℝ) : prefixMixture (fun _ => 1) T t = 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [prefixMixture, prefixKernel]
  | @insert x T hx ih => rw [prefixMixture_insert _ _ hx, ih]; ring

theorem prefixMixture_restrict_union (f : Finset V → ℝ) (A R : Finset V)
    (hAR : Disjoint A R) (t : ℝ) :
    prefixMixture (fun S => f (S ∩ A)) (A ∪ R) t = prefixMixture f A t := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    rw [union_empty]
    apply prefixMixture_congr
    intro S hS
    rw [inter_eq_left.mpr hS]
  | @insert x R hx ih =>
    have hxA : x ∉ A := by
      intro h
      exact (disjoint_left.mp hAR h) (mem_insert_self _ _)
    have hAR' : Disjoint A R := hAR.mono_right (subset_insert _ _)
    have hxU : x ∉ A ∪ R := by simp [hxA, hx]
    rw [union_insert, prefixMixture_insert _ _ hxU]
    simp only [insert_inter_of_notMem hxA]
    rw [ih hAR']
    ring

/-- Coordinates outside A sum to total probability one. -/
theorem prefixMixture_restrict (f : Finset V → ℝ) (T A : Finset V) (hA : A ⊆ T) (t : ℝ) :
    prefixMixture (fun S => f (S ∩ A)) T t = prefixMixture f A t := by
  have hh := prefixMixture_restrict_union f A (T \ A) disjoint_sdiff_self_right t
  rwa [union_sdiff_of_subset hA] at hh

theorem prefixMixture_card_event (T : Finset V) (k : ℕ) (t : ℝ) :
    prefixMixture (fun S => if S.card = k then 1 else 0) T t = bernsteinMass T.card k t := by
  classical
  unfold prefixMixture
  simp only [mul_ite, mul_one, mul_zero]
  rw [← sum_filter, ← powersetCard_eq_filter]
  have he : ∀ S ∈ powersetCard k T, prefixKernel T S t = t^k * (1-t)^(T.card-k) := by
    intro S hS
    unfold prefixKernel
    rw [(mem_powersetCard.mp hS).2]
  rw [sum_congr rfl he]
  simp only [sum_const, card_powersetCard, nsmul_eq_mul, bernsteinMass]

theorem prefixMixture_inter_card_event (T A : Finset V) (hA : A ⊆ T) (k : ℕ) (t : ℝ) :
    prefixMixture (fun S => if (S ∩ A).card = k then 1 else 0) T t = bernsteinMass A.card k t := by
  rw [prefixMixture_restrict (fun S => if S.card = k then 1 else 0) T A hA,
    prefixMixture_card_event]

end DirectionA
