import DirectionA.LocalDefectMargin

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def prefixRemainder (S : Finset V) (u v : V) : Finset V :=
  univ \ insert u (insert v S)

def HasOrderedPrefix (S : Finset V) (u v : V) (π : Orders V) : Prop :=
  orderRank π u = S.card ∧ orderRank π v = S.card + 1 ∧
    ∀ x, x ∈ S ↔ orderRank π x < S.card

theorem before_univ_eq_rank (π : Orders V) (x : V) :
    before univ (orderRank π) x = orderRank π x := by
  classical
  have he : ((univ : Finset V).filter (fun y => orderRank π y < orderRank π x)).image π = Iio (π x) := by
    ext i
    simp only [mem_image, mem_filter, mem_univ, true_and, mem_Iio]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hi
      refine ⟨π.symm i, ?_, by simp⟩
      change i.val < (π x).val at hi
      simpa only [orderRank, Equiv.apply_symm_apply] using hi
  unfold before
  rw [← card_image_of_injective _ π.injective, he, Fin.card_Iio]
  rfl

theorem exists_ordered_prefix (S : Finset V) {u v : V} (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) :
    ∃ π : Orders V, HasOrderedPrefix S u v π := by
  classical
  obtain ⟨π, hc⟩ := exists_order_comparisons (prefixRank S u v) (prefixRank_injective S u v)
  have hfirst : (univ.filter fun x => orderRank π x < orderRank π u) = S := by
    ext x
    simp only [mem_filter, mem_univ, true_and, hc, prefixRank_before_first S hu hv huv]
  have hsecond : (univ.filter fun x => orderRank π x < orderRank π v) = insert u S := by
    ext x
    simp only [mem_filter, mem_univ, true_and, hc, prefixRank_before_second S hu hv huv, mem_insert]
    exact or_comm
  have hru : orderRank π u = S.card := by
    rw [← before_univ_eq_rank]
    exact congrArg Finset.card hfirst
  have hrv : orderRank π v = S.card + 1 := by
    rw [← before_univ_eq_rank]
    change (univ.filter fun x => orderRank π x < orderRank π v).card = _
    rw [hsecond, card_insert_of_notMem hu]
  refine ⟨π, hru, hrv, ?_⟩
  intro x
  rw [← hru, hc, prefixRank_before_first S hu hv huv]

theorem prefixRemainder_card (S : Finset V) {u v : V}
    (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) :
    S.card + 2 + (prefixRemainder S u v).card = Fintype.card V := by
  classical
  have hh : (prefixRemainder S u v).card + (insert u (insert v S)).card = Fintype.card V := by
    simpa only [prefixRemainder, card_univ] using
      card_sdiff_add_card_eq_card (subset_univ (insert u (insert v S)))
  have hc : (insert u (insert v S)).card = S.card + 2 := by
    rw [card_insert_of_notMem (by simp [hu, huv]), card_insert_of_notMem hv]
  rw [hc] at hh
  omega

theorem liftBlockPerm_apply_not_mem (B : Finset V) (σ : Equiv.Perm B) {x : V} (hx : x ∉ B) :
    liftBlockPerm B σ x = x := by classical simp [liftBlockPerm, hx]

theorem liftBlockPerm_mem_iff (B : Finset V) (σ : Equiv.Perm B) (x : V) :
    liftBlockPerm B σ x ∈ B ↔ x ∈ B := by
  classical
  by_cases hx : x ∈ B
  · rw [liftBlockPerm_apply_mem B σ hx]
    exact iff_of_true (σ ⟨x, hx⟩).property hx
  · rw [liftBlockPerm_apply_not_mem B σ hx]

theorem relativeOrder_lift_disjoint (π : Orders V) (S T : Finset V) (hST : Disjoint S T)
    (σ : Equiv.Perm S) : relativeOrder (relabelOrders (liftBlockPerm S σ) π) T = relativeOrder π T := by
  classical
  apply orders_ext_of_comparisons
  intro x y
  rw [relativeOrder_lt_iff, relativeOrder_lt_iff]
  have hx : x.val ∉ S := fun hh => disjoint_left.mp hST hh x.property
  have hy : y.val ∉ S := fun hh => disjoint_left.mp hST hh y.property
  change orderRank π (liftBlockPerm S σ x.val) < orderRank π (liftBlockPerm S σ y.val) ↔ _
  rw [liftBlockPerm_apply_not_mem S σ hx, liftBlockPerm_apply_not_mem S σ hy]

theorem hasOrderedPrefix_relabel (S : Finset V) (u v : V) (π : Orders V)
    (hp : HasOrderedPrefix S u v π) (σ : Equiv.Perm V)
    (hu : σ u = u) (hv : σ v = v) (hS : ∀ x, σ x ∈ S ↔ x ∈ S) :
    HasOrderedPrefix S u v (relabelOrders σ π) := by
  refine ⟨?_, ?_, ?_⟩
  · change orderRank π (σ u) = _
    rw [hu]
    exact hp.1
  · change orderRank π (σ v) = _
    rw [hv]
    exact hp.2.1
  · intro x
    change x ∈ S ↔ orderRank π (σ x) < S.card
    exact (hS x).symm.trans (hp.2.2 (σ x))

theorem orderedPrefix_remainder_lower (S : Finset V) (u v : V) (π : Orders V)
    (hp : HasOrderedPrefix S u v π) {x : V} (hx : x ∈ prefixRemainder S u v) :
    S.card + 2 ≤ orderRank π x := by
  classical
  have hxS : x ∉ S := fun hh => (mem_sdiff.mp hx).2 (mem_insert_of_mem (mem_insert_of_mem hh))
  have hxu : x ≠ u := fun he => (mem_sdiff.mp hx).2 (mem_insert.mpr (Or.inl he))
  have hxv : x ≠ v := fun he => (mem_sdiff.mp hx).2 (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl he))))
  have hnot : ¬orderRank π x < S.card := fun hh => hxS ((hp.2.2 x).mpr hh)
  have hne₁ : orderRank π x ≠ S.card := by
    rw [← hp.1]
    exact fun he => hxu (orderRank_injective π he)
  have hne₂ : orderRank π x ≠ S.card + 1 := by
    rw [← hp.2.1]
    exact fun he => hxv (orderRank_injective π he)
  omega

theorem orderedPrefix_unique (S : Finset V) (u v : V) (π τ : Orders V)
    (hp : HasOrderedPrefix S u v π) (hq : HasOrderedPrefix S u v τ)
    (hS : relativeOrder π S = relativeOrder τ S)
    (hR : relativeOrder π (prefixRemainder S u v) = relativeOrder τ (prefixRemainder S u v)) : π = τ := by
  classical
  apply orders_ext_of_comparisons
  intro x y
  by_cases hxS : x ∈ S
  · by_cases hyS : y ∈ S
    · exact relative_comparison_congr S π τ hS hxS hyS
    · have hxπ := (hp.2.2 x).mp hxS
      have hxτ := (hq.2.2 x).mp hxS
      have hyπ : ¬orderRank π y < S.card := fun hh => hyS ((hp.2.2 y).mpr hh)
      have hyτ : ¬orderRank τ y < S.card := fun hh => hyS ((hq.2.2 y).mpr hh)
      omega
  · by_cases hyS : y ∈ S
    · have hyπ := (hp.2.2 y).mp hyS
      have hyτ := (hq.2.2 y).mp hyS
      have hxπ : ¬orderRank π x < S.card := fun hh => hxS ((hp.2.2 x).mpr hh)
      have hxτ : ¬orderRank τ x < S.card := fun hh => hxS ((hq.2.2 x).mpr hh)
      omega
    · by_cases hxu : x = u <;> by_cases hxv : x = v <;> by_cases hyu : y = u <;> by_cases hyv : y = v
      all_goals first
        | subst x; subst y; simp only [hp.1, hp.2.1, hq.1, hq.2.1]
        | skip
      all_goals first
        | subst x
          have hyR : y ∈ prefixRemainder S u v := by simp [prefixRemainder, hyS, hyu, hyv]
          have hyπ := orderedPrefix_remainder_lower S u v π hp hyR
          have hyτ := orderedPrefix_remainder_lower S u v τ hq hyR
          simp only [hp.1, hp.2.1, hq.1, hq.2.1]
          omega
        | subst y
          have hxR : x ∈ prefixRemainder S u v := by simp [prefixRemainder, hxS, hxu, hxv]
          have hxπ := orderedPrefix_remainder_lower S u v π hp hxR
          have hxτ := orderedPrefix_remainder_lower S u v τ hq hxR
          simp only [hp.1, hp.2.1, hq.1, hq.2.1]
          omega
        | exact relative_comparison_congr (prefixRemainder S u v) π τ hR
            (by simp [prefixRemainder, hxS, hxu, hxv]) (by simp [prefixRemainder, hyS, hyu, hyv])

theorem liftBlockPerm_preserves_disjoint (S T : Finset V) (hST : Disjoint S T)
    (σ : Equiv.Perm T) (x : V) : liftBlockPerm T σ x ∈ S ↔ x ∈ S := by
  classical
  by_cases hx : x ∈ T
  · have hxS : x ∉ S := fun hh => disjoint_left.mp hST hh hx
    have hσT : liftBlockPerm T σ x ∈ T := (liftBlockPerm_mem_iff T σ x).mpr hx
    have hσS : liftBlockPerm T σ x ∉ S := fun hh => disjoint_left.mp hST hh hσT
    exact iff_of_false hσS hxS
  · rw [liftBlockPerm_apply_not_mem T σ hx]

theorem prefixRemainder_disjoint (S : Finset V) (u v : V) : Disjoint S (prefixRemainder S u v) := by
  classical
  apply disjoint_left.mpr
  intro x hx hxR
  exact (mem_sdiff.mp hxR).2 (mem_insert_of_mem (mem_insert_of_mem hx))

/-- Every independent pair of internal orders is realized by an actual
full order with exactly S before the adjacent ordered pair u,v. -/
theorem realize_prefix_relative_orders (S : Finset V) {u v : V}
    (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v)
    (ρ : Orders S) (η : Orders (prefixRemainder S u v)) :
    ∃ π : Orders V, HasOrderedPrefix S u v π ∧ relativeOrder π S = ρ ∧
      relativeOrder π (prefixRemainder S u v) = η := by
  classical
  obtain ⟨π₀, hp₀⟩ := exists_ordered_prefix S hu hv huv
  let σ : Equiv.Perm S := ρ.trans (relativeOrder π₀ S).symm
  let π₁ := relabelOrders (liftBlockPerm S σ) π₀
  have hp₁ : HasOrderedPrefix S u v π₁ := hasOrderedPrefix_relabel S u v π₀ hp₀ (liftBlockPerm S σ)
    (liftBlockPerm_apply_not_mem S σ hu) (liftBlockPerm_apply_not_mem S σ hv) (liftBlockPerm_mem_iff S σ)
  have hρ : relativeOrder π₁ S = ρ := by
    change relativeOrder (relabelOrders (liftBlockPerm S σ) π₀) S = _
    rw [relativeOrder_relabel]
    ext x
    simp [σ]
  let R := prefixRemainder S u v
  let κ : Equiv.Perm R := η.trans (relativeOrder π₁ R).symm
  let π₂ := relabelOrders (liftBlockPerm R κ) π₁
  have huR : u ∉ R := by simp [R, prefixRemainder]
  have hvR : v ∉ R := by simp [R, prefixRemainder]
  have hSR : Disjoint S R := prefixRemainder_disjoint S u v
  have hp₂ : HasOrderedPrefix S u v π₂ := hasOrderedPrefix_relabel S u v π₁ hp₁ (liftBlockPerm R κ)
    (liftBlockPerm_apply_not_mem R κ huR) (liftBlockPerm_apply_not_mem R κ hvR)
    (liftBlockPerm_preserves_disjoint S R hSR κ)
  refine ⟨π₂, hp₂, ?_, ?_⟩
  · exact (relativeOrder_lift_disjoint π₁ R S hSR.symm κ).trans hρ
  · change relativeOrder (relabelOrders (liftBlockPerm R κ) π₁) R = η
    rw [relativeOrder_relabel]
    ext x
    simp [κ]

noncomputable def prefixOrders (S : Finset V) (u v : V) : Finset (Orders V) := by
  classical exact univ.filter (HasOrderedPrefix S u v)

theorem mem_prefixOrders (S : Finset V) (u v : V) (π : Orders V) :
    π ∈ prefixOrders S u v ↔ HasOrderedPrefix S u v π := by classical simp [prefixOrders]

/-- Exact prefix-event counting by a proved bijection with the product
of the two internal-order spaces. -/
theorem prefixOrders_card (S : Finset V) {u v : V} (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) :
    (prefixOrders S u v).card = S.card.factorial * (prefixRemainder S u v).card.factorial := by
  classical
  let f : prefixOrders S u v → Orders S × Orders (prefixRemainder S u v) :=
    fun π => (relativeOrder π.val S, relativeOrder π.val (prefixRemainder S u v))
  have hinj : Function.Injective f := by
    intro π τ he
    apply Subtype.ext
    apply orderedPrefix_unique S u v π.val τ.val
      ((mem_prefixOrders S u v π.val).mp π.property) ((mem_prefixOrders S u v τ.val).mp τ.property)
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  have hsurj : Function.Surjective f := by
    rintro ⟨ρ, η⟩
    obtain ⟨π, hp, hρ, hη⟩ := realize_prefix_relative_orders S hu hv huv ρ η
    exact ⟨⟨π, (mem_prefixOrders S u v π).mpr hp⟩, Prod.ext hρ hη⟩
  have hc := Fintype.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
  rw [Fintype.card_coe, Fintype.card_prod, localOrders_card_factorial, localOrders_card_factorial] at hc
  exact hc

end DirectionA
