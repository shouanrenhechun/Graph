import DirectionA.SelectionRigidity

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def score (G : SimpleGraph V) (C : Finset V) (k : ℕ)
    (w : V → ℝ) (r : V → ℕ) : ℝ := by
  classical exact ∑ v ∈ C, if before (neighbors G C v) r v ≤ k then w v else 0

theorem score_order (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    (π : Orders V) : score G C k w (orderRank π) = rankWeight G C k w π := by
  classical
  unfold score rankWeight rankSelection
  rw [sum_filter]
  apply sum_congr rfl
  intro v hv
  rw [before_closedWithin]
  split_ifs <;> first | rfl | omega

theorem score_injective_order (G : SimpleGraph V) (C : Finset V) (k : ℕ)
    (w : V → ℝ) (r : V → ℕ) (hr : Function.Injective r) :
    ∃ π : Orders V, score G C k w r = rankWeight G C k w π := by
  classical
  letI : LinearOrder V := LinearOrder.lift' r hr
  let e := (univ : Finset V).orderIsoOfFin (by simp : (univ : Finset V).card = Fintype.card V)
  let π : Orders V :=
    { toFun := fun v => e.symm ⟨v, mem_univ _⟩
      invFun := fun i => (e i).val
      left_inv := by intro v; simp
      right_inv := by intro i; simp }
  have hlt : ∀ x y, orderRank π x < orderRank π y ↔ r x < r y := by
    intro x y
    change e.symm ⟨x, mem_univ _⟩ < e.symm ⟨y, mem_univ _⟩ ↔ r x < r y
    exact e.symm.lt_iff_lt
  refine ⟨π, ?_⟩
  rw [← score_order]
  unfold score
  apply sum_congr rfl
  intro v hv
  have he : before (neighbors G C v) r v = before (neighbors G C v) (orderRank π) v := by
    unfold before
    congr 1
    ext x
    simp only [mem_filter, hlt]
  rw [he]

theorem every_injective_score (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    (heq : beta C (DegenerateOn G k) (degenerate_empty G k) w =
      ∑ v ∈ C, w v * selectionProbability k (degreeIn G C v))
    (r : V → ℕ) (hr : Function.Injective r) :
    score G C k w r = ∑ v ∈ C, w v * selectionProbability k (degreeIn G C v) := by
  obtain ⟨π, he⟩ := score_injective_order G C k w r hr
  rw [he]
  exact every_order_tight G C k w heq π

noncomputable def index (v : V) : ℕ := (Fintype.equivFin V v).val

theorem index_lt (v : V) : index v < Fintype.card V := (Fintype.equivFin V v).isLt

theorem index_injective : Function.Injective (index (V := V)) := by
  intro x y he
  exact (Fintype.equivFin V).injective (Fin.ext he)

noncomputable def blockRank (tag : V → ℕ) (v : V) : ℕ :=
  tag v * (Fintype.card V + 1) + index v

theorem blockRank_injective (tag : V → ℕ) : Function.Injective (blockRank tag) := by
  intro x y he
  apply index_injective
  have hx := index_lt x
  have hy := index_lt y
  have hm := congrArg (fun n => n % (Fintype.card V + 1)) he
  simpa [blockRank, Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt (by omega : index x < Fintype.card V + 1),
    Nat.mod_eq_of_lt (by omega : index y < Fintype.card V + 1)] using hm

theorem blockRank_lt_of_tag_lt {tag : V → ℕ} {x y : V} (h : tag x < tag y) :
    blockRank tag x < blockRank tag y := by
  have hx := index_lt x
  have hy := index_lt y
  unfold blockRank
  have hh : (tag x + 1) * (Fintype.card V + 1) ≤ tag y * (Fintype.card V + 1) :=
    Nat.mul_le_mul_right _ h
  rw [Nat.add_mul, Nat.one_mul] at hh
  omega

noncomputable def prefixTag (S : Finset V) (u v : V) (x : V) : ℕ := by
  classical exact if x ∈ S then 0 else if x = u then 1 else if x = v then 2 else 3

noncomputable def prefixRank (S : Finset V) (u v : V) : V → ℕ := blockRank (prefixTag S u v)

theorem prefixRank_injective (S : Finset V) (u v : V) :
    Function.Injective (prefixRank S u v) := blockRank_injective _

theorem prefixRank_before_first (S : Finset V) {u v x : V} (hu : u ∉ S) (hv : v ∉ S)
    (huv : u ≠ v) : prefixRank S u v x < prefixRank S u v u ↔ x ∈ S := by
  classical
  by_cases hx : x ∈ S
  · exact ⟨fun _ => hx, fun _ => blockRank_lt_of_tag_lt (by simp [prefixTag, hu, hx])⟩
  · have hi := index_lt x
    have hj := index_lt u
    simp only [hx, iff_false]
    by_cases hxu : x = u
    · subst x; exact lt_irrefl _
    · by_cases hxv : x = v
      · subst x
        exact (blockRank_lt_of_tag_lt (tag := prefixTag S u v) (x := u) (y := v)
          (by simp [prefixTag, hu, hv, huv, Ne.symm huv])).not_gt
      · have hh := blockRank_lt_of_tag_lt (tag := prefixTag S u v) (x := u) (y := x)
          (by simp [prefixTag, hu, hx, hxu, hxv])
        exact hh.not_gt

theorem prefixRank_before_second (S : Finset V) {u v x : V} (hu : u ∉ S) (hv : v ∉ S)
    (huv : u ≠ v) : prefixRank S u v x < prefixRank S u v v ↔ x ∈ S ∨ x = u := by
  classical
  by_cases hx : x ∈ S
  · exact ⟨fun _ => Or.inl hx, fun _ => blockRank_lt_of_tag_lt
      (by simp [prefixTag, hx, hv, Ne.symm huv])⟩
  · by_cases hxu : x = u
    · subst x
      exact ⟨fun _ => Or.inr rfl, fun _ => blockRank_lt_of_tag_lt
        (by simp [prefixTag, hu, hv, huv, Ne.symm huv])⟩
    · simp only [hx, hxu, or_self, iff_false]
      by_cases hxv : x = v
      · subst x; exact lt_irrefl _
      · have hh := blockRank_lt_of_tag_lt (tag := prefixTag S u v) (x := v) (y := x)
          (by simp [prefixTag, hv, Ne.symm huv, hx, hxu, hxv])
        exact hh.not_gt

theorem prefixRank_other (S : Finset V) {u v z : V} (hzu : z ≠ u) (hzv : z ≠ v) :
    prefixRank S u v z = prefixRank S v u z := by
  classical simp [prefixRank, blockRank, prefixTag, hzu, hzv]

theorem prefixRank_other_comparison (S : Finset V) {u v z : V}
    (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) (hzu : z ≠ u) (hzv : z ≠ v) (x : V) :
    (prefixRank S u v x < prefixRank S u v z) ↔
      (prefixRank S v u x < prefixRank S v u z) := by
  classical
  by_cases hxu : x = u
  · subst x
    by_cases hz : z ∈ S
    · apply iff_of_false
      · exact (blockRank_lt_of_tag_lt (tag := prefixTag S u v) (x := z) (y := u)
          (by simp [prefixTag, hz, hu])).not_gt
      · exact (blockRank_lt_of_tag_lt (tag := prefixTag S v u) (x := z) (y := u)
          (by simp [prefixTag, hz, hu, huv])).not_gt
    · apply iff_of_true
      · exact blockRank_lt_of_tag_lt (by simp [prefixTag, hu, hz, hzu, hzv])
      · exact blockRank_lt_of_tag_lt (by simp [prefixTag, hu, huv, hz, hzu, hzv])
  · by_cases hxv : x = v
    · subst x
      by_cases hz : z ∈ S
      · apply iff_of_false
        · exact (blockRank_lt_of_tag_lt (tag := prefixTag S u v) (x := z) (y := v)
            (by simp [prefixTag, hz, hv, Ne.symm huv])).not_gt
        · exact (blockRank_lt_of_tag_lt (tag := prefixTag S v u) (x := z) (y := v)
            (by simp [prefixTag, hz, hv])).not_gt
      · apply iff_of_true
        · exact blockRank_lt_of_tag_lt (by simp [prefixTag, hv, Ne.symm huv, hz, hzu, hzv])
        · exact blockRank_lt_of_tag_lt (by simp [prefixTag, hv, hz, hzu, hzv])
    · rw [prefixRank_other S hxu hxv, prefixRank_other S hzu hzv]

theorem before_prefix_first (T S : Finset V) {u v : V} (hu : u ∉ S) (hv : v ∉ S)
    (huv : u ≠ v) : before T (prefixRank S u v) u = (T ∩ S).card := by
  classical
  unfold before
  congr 1
  ext x
  simp only [mem_filter, mem_inter, prefixRank_before_first S hu hv huv]

theorem before_prefix_second (T S : Finset V) {u v : V} (hu : u ∉ S) (hv : v ∉ S)
    (huv : u ≠ v) (huT : u ∈ T) : before T (prefixRank S u v) v = (T ∩ S).card + 1 := by
  classical
  have he : T.filter (fun x => prefixRank S u v x < prefixRank S u v v) = insert u (T ∩ S) := by
    ext x
    simp only [mem_filter, mem_inter, mem_insert, prefixRank_before_second S hu hv huv]
    constructor
    · rintro ⟨hx, hxS | rfl⟩
      · exact Or.inr ⟨hx, hxS⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨hx, hxS⟩)
      · exact ⟨huT, Or.inr rfl⟩
      · exact ⟨hx, Or.inl hxS⟩
  unfold before
  rw [he, card_insert_of_notMem (by simp [hu])]

theorem before_prefix_other (T S : Finset V) {u v z : V}
    (hu : u ∉ S) (hv : v ∉ S) (huv : u ≠ v) (hzu : z ≠ u) (hzv : z ≠ v) :
    before T (prefixRank S u v) z = before T (prefixRank S v u) z := by
  classical
  unfold before
  congr 1
  ext x
  simp only [mem_filter, prefixRank_other_comparison S hu hv huv hzu hzv]

theorem threshold_jump (n k : ℕ) (w : ℝ) :
    (if n ≤ k then w else 0) - (if n + 1 ≤ k then w else 0) = if n = k then w else 0 := by
  by_cases he : n = k
  · subst n; simp
  · by_cases hlt : n < k
    · have hh : n + 1 ≤ k := by omega
      simp [hlt.le, hh, he]
    · have hh : ¬ n ≤ k := by omega
      have hh' : ¬ n + 1 ≤ k := by omega
      simp [hh, hh', he]

/-- The exact adjacent-prefix exchange equation A2.18, derived from the
actual weighted selection equality rather than an assumed exchange oracle. -/
theorem prefix_exchange_equation (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    (heq : beta C (DegenerateOn G k) (degenerate_empty G k) w =
      ∑ v ∈ C, w v * selectionProbability k (degreeIn G C v))
    {u v : V} (huC : u ∈ C) (hvC : v ∈ C) (hadj : G.Adj u v)
    (S : Finset V) (hu : u ∉ S) (hv : v ∉ S) :
    (if (neighbors G C u ∩ S).card = k then w u else 0) =
      (if (neighbors G C v ∩ S).card = k then w v else 0) := by
  classical
  have huv : u ≠ v := hadj.ne
  have huvT : u ∈ neighbors G C v := mem_filter.mpr ⟨huC, hadj.symm⟩
  have hvuT : v ∈ neighbors G C u := mem_filter.mpr ⟨hvC, hadj⟩
  have he := (every_injective_score G C k w heq (prefixRank S u v) (prefixRank_injective S u v)).trans
    (every_injective_score G C k w heq (prefixRank S v u) (prefixRank_injective S v u)).symm
  have hsplit (f : V → ℝ) : (∑ z ∈ C, f z) =
      (∑ z ∈ (C.erase u).erase v, f z) + f v + f u := by
    have hv' : v ∈ C.erase u := mem_erase.mpr ⟨Ne.symm huv, hvC⟩
    rw [← sum_erase_add C f huC, ← sum_erase_add (C.erase u) f hv']
  unfold score at he
  rw [hsplit, hsplit] at he
  have hbulk : (∑ z ∈ (C.erase u).erase v,
      if before (neighbors G C z) (prefixRank S u v) z ≤ k then w z else 0) =
      ∑ z ∈ (C.erase u).erase v,
      if before (neighbors G C z) (prefixRank S v u) z ≤ k then w z else 0 := by
    apply sum_congr rfl
    intro z hz
    rw [before_prefix_other _ S hu hv huv (mem_erase.mp (mem_erase.mp hz).2).1 (mem_erase.mp hz).1]
  rw [hbulk, before_prefix_first _ S hu hv huv,
    before_prefix_second _ S hu hv huv huvT,
    before_prefix_first _ S hv hu (Ne.symm huv),
    before_prefix_second _ S hv hu (Ne.symm huv) hvuT] at he
  have h₁ := threshold_jump (neighbors G C u ∩ S).card k (w u)
  have h₂ := threshold_jump (neighbors G C v ∩ S).card k (w v)
  linarith

end DirectionA
