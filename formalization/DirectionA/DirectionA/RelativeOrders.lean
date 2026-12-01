import DirectionA.LocalSwapGain

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def relativeOrder (π : Orders V) (B : Finset V) : Orders B := by
  classical
  letI : LinearOrder V := LinearOrder.lift' (orderRank π) (orderRank_injective π)
  exact ((B.orderIsoOfFin (by simp : B.card = Fintype.card B)).toEquiv).symm

theorem relativeOrder_lt_iff (π : Orders V) (B : Finset V) (x y : B) :
    orderRank (relativeOrder π B) x < orderRank (relativeOrder π B) y ↔
      orderRank π x.val < orderRank π y.val := by
  classical
  letI : LinearOrder V := LinearOrder.lift' (orderRank π) (orderRank_injective π)
  exact (B.orderIsoOfFin (by simp : B.card = Fintype.card B)).symm.lt_iff_lt

theorem orders_ext_of_comparisons (f g : Orders V)
    (h : ∀ x y, orderRank f x < orderRank f y ↔ orderRank g x < orderRank g y) : f = g := by
  let e : Fin (Fintype.card V) ≃o Fin (Fintype.card V) :=
    { toEquiv := f.symm.trans g
      map_rel_iff' := by
        intro i j
        change (g (f.symm i)).val ≤ (g (f.symm j)).val ↔ i.val ≤ j.val
        have hh := h (f.symm j) (f.symm i)
        simp only [orderRank, Equiv.apply_symm_apply] at hh
        simpa only [not_lt] using not_congr hh.symm }
  ext x
  have he : e (f x) = g x := by
    change g (f.symm (f x)) = g x
    rw [Equiv.symm_apply_apply]
  have hf := Fin.coe_orderIso_apply e (f x)
  rw [he] at hf
  exact hf.symm

noncomputable def liftBlockPerm (B : Finset V) (τ : Equiv.Perm B) : Equiv.Perm V := by
  classical
  exact
    { toFun := fun x => if hx : x ∈ B then (τ ⟨x, hx⟩).val else x
      invFun := fun x => if hx : x ∈ B then (τ.symm ⟨x, hx⟩).val else x
      left_inv := by
        intro x
        by_cases hx : x ∈ B
        · simp only [dif_pos hx, dif_pos (τ ⟨x, hx⟩).property]
          exact congrArg Subtype.val (τ.symm_apply_apply ⟨x, hx⟩)
        · simp only [dif_neg hx]
      right_inv := by
        intro x
        by_cases hx : x ∈ B
        · simp only [dif_pos hx, dif_pos (τ.symm ⟨x, hx⟩).property]
          exact congrArg Subtype.val (τ.apply_symm_apply ⟨x, hx⟩)
        · simp only [dif_neg hx] }

theorem liftBlockPerm_apply_mem (B : Finset V) (τ : Equiv.Perm B) {x : V} (hx : x ∈ B) :
    liftBlockPerm B τ x = (τ ⟨x, hx⟩).val := by
  classical simp [liftBlockPerm, hx]

noncomputable def relabelOrders (τ : Equiv.Perm V) : Orders V ≃ Orders V :=
  { toFun := fun π => τ.trans π
    invFun := fun π => τ.symm.trans π
    left_inv := by intro π; ext x; simp
    right_inv := by intro π; ext x; simp }

theorem relativeOrder_relabel (π : Orders V) (B : Finset V) (τ : Equiv.Perm B) :
    relativeOrder (relabelOrders (liftBlockPerm B τ) π) B = τ.trans (relativeOrder π B) := by
  classical
  apply orders_ext_of_comparisons
  intro x y
  rw [relativeOrder_lt_iff]
  change orderRank π (liftBlockPerm B τ x.val) < orderRank π (liftBlockPerm B τ y.val) ↔
    orderRank (relativeOrder π B) (τ x) < orderRank (relativeOrder π B) (τ y)
  rw [relativeOrder_lt_iff, liftBlockPerm_apply_mem B τ x.property, liftBlockPerm_apply_mem B τ y.property]

noncomputable def relativeOrderHits (B : Finset V) (ρ : Orders B) : ℝ := by
  classical exact ∑ π : Orders V, if relativeOrder π B = ρ then 1 else 0

theorem relativeOrder_hits_equal (B : Finset V) (ρ η : Orders B) :
    relativeOrderHits B ρ = relativeOrderHits B η := by
  classical
  let τ : Equiv.Perm B := ρ.trans η.symm
  have hτη : τ.trans η = ρ := by ext x; simp [τ]
  have hiff (q : Orders B) : τ.trans q = ρ ↔ q = η := by
    rw [← hτη]
    constructor
    · intro he
      ext x
      have hh := congrArg (fun q : Orders B => q (τ.symm x)) he
      exact congrArg Fin.val (by simpa using hh : q x = η x)
    · intro he; rw [he]
  unfold relativeOrderHits
  calc
    (∑ π : Orders V, if relativeOrder π B = ρ then (1 : ℝ) else 0) =
        ∑ π : Orders V, if relativeOrder (relabelOrders (liftBlockPerm B τ) π) B = ρ then 1 else 0 :=
      ((relabelOrders (liftBlockPerm B τ)).sum_comp _).symm
    _ = _ := by
      apply sum_congr rfl
      intro π hπ
      have hi : relativeOrder (relabelOrders (liftBlockPerm B τ) π) B = ρ ↔
          relativeOrder π B = η := by
        rw [relativeOrder_relabel]
        exact hiff _
      by_cases hh : relativeOrder π B = η
      · simp only [ite_eq_left (hi.mpr hh), ite_eq_left hh]
      · have hn : ¬ relativeOrder (relabelOrders (liftBlockPerm B τ) π) B = ρ := fun he => hh (hi.mp he)
        simp only [ite_eq_right hn, ite_eq_right hh]

theorem relativeOrder_hits_total (B : Finset V) :
    (∑ ρ : Orders B, relativeOrderHits B ρ) = Fintype.card (Orders V) := by
  classical
  unfold relativeOrderHits
  rw [sum_comm]
  simp

/-- Uniform global orders induce exactly the uniform relative-order law
on every vertex block, for every finite block size (including zero). -/
theorem relativeOrder_uniform_sum (B : Finset V) (f : Orders B → ℝ) :
    (Fintype.card (Orders B) : ℝ) * (∑ π : Orders V, f (relativeOrder π B)) =
      (Fintype.card (Orders V) : ℝ) * ∑ ρ : Orders B, f ρ := by
  classical
  let η : Orders B := Fintype.equivFin B
  let h := relativeOrderHits B η
  have heq : ∀ ρ : Orders B, relativeOrderHits B ρ = h := fun ρ => relativeOrder_hits_equal B ρ η
  have hcount : (Fintype.card (Orders B) : ℝ) * h = Fintype.card (Orders V) := by
    have hh := relativeOrder_hits_total B
    simp_rw [heq] at hh
    simpa using hh
  have hsum : (∑ π : Orders V, f (relativeOrder π B)) = h * ∑ ρ : Orders B, f ρ := by
    calc
      _ = ∑ π : Orders V, ∑ ρ : Orders B, if relativeOrder π B = ρ then f ρ else 0 := by
        apply sum_congr rfl
        intro π hπ
        simp
      _ = ∑ ρ : Orders B, ∑ π : Orders V, if relativeOrder π B = ρ then f ρ else 0 := sum_comm
      _ = ∑ ρ : Orders B, relativeOrderHits B ρ * f ρ := by
        apply sum_congr rfl
        intro ρ hρ
        unfold relativeOrderHits
        rw [sum_mul]
        apply sum_congr rfl
        intro π hπ
        split_ifs <;> ring
      _ = _ := by simp_rw [heq]; rw [mul_sum]
  rw [hsum, ← mul_assoc, hcount]

noncomputable def extendRelativeOrder (B : Finset V) (ρ : Orders B) : Orders V :=
  let π : Orders V := Fintype.equivFin V
  relabelOrders (liftBlockPerm B (ρ.trans (relativeOrder π B).symm)) π

theorem relativeOrder_extend (B : Finset V) (ρ : Orders B) :
    relativeOrder (extendRelativeOrder B ρ) B = ρ := by
  rw [extendRelativeOrder, relativeOrder_relabel]
  ext x
  simp

theorem local_statistic_uniform_sum (B : Finset V) (g : Orders V → ℝ)
    (hlocal : ∀ π τ, relativeOrder π B = relativeOrder τ B → g π = g τ) :
    (Fintype.card (Orders B) : ℝ) * (∑ π : Orders V, g π) =
      (Fintype.card (Orders V) : ℝ) * ∑ ρ : Orders B, g (extendRelativeOrder B ρ) := by
  have hpoint : ∀ π : Orders V, g π = g (extendRelativeOrder B (relativeOrder π B)) := by
    intro π
    apply hlocal
    rw [relativeOrder_extend]
  have hsum : (∑ π : Orders V, g π) =
      ∑ π : Orders V, g (extendRelativeOrder B (relativeOrder π B)) := sum_congr rfl (fun π _ => hpoint π)
  rw [hsum]
  exact relativeOrder_uniform_sum B (fun ρ => g (extendRelativeOrder B ρ))

end DirectionA
