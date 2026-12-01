import DirectionA.SampledUncoveredEvents
import Mathlib.Logic.Equiv.Prod
import Mathlib.SetTheory.Cardinal.Finite

namespace DirectionA
open Finset ForestBipartite DominationTransfer

noncomputable def finiteEventFrequency {Ω : Type*} (P : Ω → Prop) : ℝ :=
  (Nat.card {ω // P ω} : ℝ) / Nat.card Ω

theorem finiteEventFrequency_congr {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop}
    (h : ∀ ω, P ω ↔ Q ω) : finiteEventFrequency P = finiteEventFrequency Q := by
  classical
  unfold finiteEventFrequency
  rw [Nat.card_congr (Equiv.subtypeEquivRight h)]

theorem finiteEventFrequency_equiv {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (e : Ω ≃ Ξ) (P : Ω → Prop) (Q : Ξ → Prop) (h : ∀ ω, P ω ↔ Q (e ω)) :
    finiteEventFrequency P = finiteEventFrequency Q := by
  classical
  unfold finiteEventFrequency
  rw [Nat.card_congr (e.subtypeEquiv h), Nat.card_congr e]

theorem finiteEventFrequency_product {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ]
    (P : Ω → Prop) (Q : Ξ → Prop) :
    finiteEventFrequency (fun z : Ω × Ξ => P z.1 ∧ Q z.2) =
      finiteEventFrequency P * finiteEventFrequency Q := by
  classical
  unfold finiteEventFrequency
  rw [Nat.card_congr Equiv.subtypeProdEquivProd, Nat.card_prod, Nat.card_prod]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem finiteEventFrequency_fst {Ω Ξ : Type*} [Fintype Ω] [Fintype Ξ] [Nonempty Ξ]
    (P : Ω → Prop) : finiteEventFrequency (fun z : Ω × Ξ => P z.1) = finiteEventFrequency P := by
  classical
  have hn : (Nat.card Ξ : ℝ) ≠ 0 := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast Fintype.card_ne_zero
  unfold finiteEventFrequency
  rw [Nat.card_congr Equiv.prodSubtypeFstEquivSubtypeProd, Nat.card_prod, Nat.card_prod]
  push_cast
  exact mul_div_mul_right _ _ hn

theorem finiteEventFrequency_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → Type*) [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)] (i : ι) (P : β i → Prop) :
    finiteEventFrequency (fun f : ∀ j, β j => P (f i)) = finiteEventFrequency P := by
  classical
  exact (finiteEventFrequency_equiv (Equiv.piSplitAt i β) _ (fun z => P z.1) (fun _ => Iff.rfl)).trans
    (finiteEventFrequency_fst P)

/-- Independent coordinates of the full dependent product are counted, rather
than introduced as an independence assumption. -/
theorem finiteEventFrequency_two_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → Type*) [∀ i, Fintype (β i)] [∀ i, Nonempty (β i)]
    (i j : ι) (hji : j ≠ i) (P : β i → Prop) (Q : β j → Prop) :
    finiteEventFrequency (fun f : ∀ l, β l => P (f i) ∧ Q (f j)) =
      finiteEventFrequency P * finiteEventFrequency Q := by
  classical
  calc
    _ = finiteEventFrequency (fun z : β i × (∀ l : {l // l ≠ i}, β l.val) =>
        P z.1 ∧ Q (z.2 ⟨j, hji⟩)) :=
      finiteEventFrequency_equiv (Equiv.piSplitAt i β) _ _ (fun _ => Iff.rfl)
    _ = _ := by
      exact (finiteEventFrequency_product P (fun f : ∀ l : {l // l ≠ i}, β l.val => Q (f ⟨j, hji⟩))).trans
        (congrArg (fun z => finiteEventFrequency P * z)
          (finiteEventFrequency_coordinate (fun l : {l // l ≠ i} => β l.val) ⟨j, hji⟩ Q))

theorem finiteEventFrequency_finset {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    finiteEventFrequency P = ((univ.filter P).card : ℝ) / Fintype.card Ω := by
  classical
  simp [finiteEventFrequency, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem uncoveredFrequency_eq_event {Ω W : Type*} [Fintype Ω] [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    (A : Ω → Finset W) (e : W × W) :
    uncoveredFrequency G A e = finiteEventFrequency (fun ω => EdgeUncovered G (A ω) e) := by
  classical
  rw [uncoveredFrequency_eq_card, finiteEventFrequency_finset]
  rfl

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem finiteEventFrequency_subset_avoid (S E : Finset V) (r : ℕ) :
    finiteEventFrequency (fun T : S.powersetCard r => Disjoint T.val E) = uniformAvoidProbability S E r := by
  classical
  let e : {T : S.powersetCard r // Disjoint T.val E} ≃
      {T : Finset V // T ∈ (S.powersetCard r).filter (fun T => Disjoint T E)} :=
    { toFun := fun T => ⟨T.val.val, mem_filter.mpr ⟨T.val.property, T.property⟩⟩
      invFun := fun T => ⟨⟨T.val, (mem_filter.mp T.property).1⟩, (mem_filter.mp T.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold finiteEventFrequency uniformAvoidProbability
  rw [Nat.card_congr e, Nat.card_eq_finsetCard, Nat.card_eq_finsetCard]

end DirectionA
