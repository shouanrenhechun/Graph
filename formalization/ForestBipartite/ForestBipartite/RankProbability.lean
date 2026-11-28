import ForestBipartite.Basic

/-! Finite counting for the random-order induced-forest lemma. -/

namespace ForestBipartite
open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def before (S : Finset V) (rank : V → ℕ) (v : V) : ℕ := by
  classical
  exact (S.filter fun u => rank u < rank v).card

/-- In any injective order, exactly `min k |S|` elements of `S` have fewer
than `k` predecessors in `S`. -/
theorem card_first (S : Finset V) (rank : V → ℕ)
    (hinj : Function.Injective rank) (k : ℕ) :
    (S.filter fun v => before S rank v < k).card = min k S.card := by
  classical
  letI : LinearOrder V := LinearOrder.lift' rank hinj
  let e := S.orderIsoOfFin rfl
  have hearlier : ∀ i : Fin S.card, before S rank (e i).val = i.val := by
    intro i
    unfold before
    have hcard : (S.filter fun u => rank u < rank (e i).val).card =
        ((univ : Finset (Fin S.card)).filter fun j => j < i).card := by
      apply card_bij (fun v hv => e.symm ⟨v, (mem_filter.mp hv).1⟩)
      · intro v hv
        simp only [mem_filter, mem_univ, true_and]
        have hh : (⟨v, (mem_filter.mp hv).1⟩ : S) < e i := (mem_filter.mp hv).2
        simpa using e.symm.strictMono hh
      · intro v hv w hw heq
        exact congrArg Subtype.val (e.symm.injective heq)
      · intro j hj
        refine ⟨(e j).val, mem_filter.mpr ⟨(e j).property, ?_⟩, ?_⟩
        · exact e.strictMono (mem_filter.mp hj).2
        · simp
    rw [hcard]
    have heq : ((univ : Finset (Fin S.card)).filter fun j => j < i) = Iio i := by
      ext j
      simp
    rw [heq]
    exact Fin.card_Iio i
  have hcard : (S.filter fun v => before S rank v < k).card =
      ((univ : Finset (Fin S.card)).filter fun i => i.val < k).card := by
    apply card_bij (fun v hv => e.symm ⟨v, (mem_filter.mp hv).1⟩)
    · intro v hv
      simp only [mem_filter, mem_univ, true_and]
      have hi := hearlier (e.symm ⟨v, (mem_filter.mp hv).1⟩)
      have hi' : before S rank v = (e.symm ⟨v, (mem_filter.mp hv).1⟩).val := by
        simpa using hi
      exact hi' ▸ (mem_filter.mp hv).2
    · intro v hv w hw heq
      exact congrArg Subtype.val (e.symm.injective heq)
    · intro i hi
      refine ⟨(e i).val, mem_filter.mpr ⟨(e i).property, ?_⟩, ?_⟩
      · rw [hearlier]
        exact (mem_filter.mp hi).2
      · simp
  rw [hcard]
  by_cases hk : k ≤ S.card
  · rw [Nat.min_eq_left hk]
    simpa only [Fintype.card_subtype, Finset.card_univ] using
      Fintype.card_fin_lt_of_le hk
  · have hk' : S.card ≤ k := by omega
    rw [Nat.min_eq_right hk']
    have heq : ((univ : Finset (Fin S.card)).filter fun i => i.val < k) = univ := by
      ext i
      simp only [mem_filter, mem_univ, true_and, iff_true]
      omega
    rw [heq, card_univ, Fintype.card_fin]

theorem before_transport (S : Finset V) (rank : V → ℕ) (τ : Equiv.Perm V)
    (hτ : ∀ v, τ v ∈ S ↔ v ∈ S) (v : V) :
    before S (fun u => rank (τ u)) v = before S rank (τ v) := by
  classical
  unfold before
  apply card_bij (fun u _ => τ u)
  · intro u hu
    exact mem_filter.mpr ⟨(hτ u).mpr (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩
  · intro u hu w hw huw
    exact τ.injective huw
  · intro w hw
    refine ⟨τ.symm w, mem_filter.mpr ⟨?_, ?_⟩, by simp⟩
    · exact (hτ (τ.symm w)).mp (by simpa using (mem_filter.mp hw).1)
    · simpa using (mem_filter.mp hw).2

abbrev Orders (V : Type*) [Fintype V] := V ≃ Fin (Fintype.card V)

def orderRank (π : Orders V) (v : V) : ℕ := (π v).val

theorem orderRank_injective (π : Orders V) : Function.Injective (orderRank π) := by
  intro v w hvw
  exact π.injective (Fin.ext hvw)

noncomputable def hits (S : Finset V) (v : V) : ℝ := by
  classical
  exact ∑ π : Orders V, if before S (orderRank π) v < 2 then 1 else 0

theorem hits_equal (S : Finset V) {x y : V} (hx : x ∈ S) (hy : y ∈ S) :
    hits S x = hits S y := by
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
  unfold hits
  calc
    (∑ π : Orders V, if before S (orderRank π) x < 2 then (1 : ℝ) else 0) =
        ∑ π : Orders V, if before S (orderRank (e π)) x < 2 then 1 else 0 :=
      (Equiv.sum_comp e _).symm
    _ = _ := by
      apply sum_congr rfl
      intro π hπ
      have he : orderRank (e π) = fun u => orderRank π (τ u) := by
        funext u
        simp [orderRank, e, τ]
      rw [he, before_transport S (orderRank π) τ hτ]
      simp [τ]

theorem hits_count (S : Finset V) (v : V) (hv : v ∈ S) :
    (S.card : ℝ) * hits S v =
      (Fintype.card (Orders V) : ℝ) * (min 2 S.card : ℕ) := by
  classical
  calc
    (S.card : ℝ) * hits S v = ∑ u ∈ S, hits S u := by
      have he : ∀ u ∈ S, hits S u = hits S v := fun u hu => hits_equal S hu hv
      calc
        (S.card : ℝ) * hits S v = ∑ _u ∈ S, hits S v := by simp
        _ = ∑ u ∈ S, hits S u := sum_congr rfl fun u hu => (he u hu).symm
    _ = ∑ π : Orders V, ∑ u ∈ S,
        if before S (orderRank π) u < 2 then (1 : ℝ) else 0 := by
      unfold hits
      rw [sum_comm]
    _ = ∑ _π : Orders V, ((min 2 S.card : ℕ) : ℝ) := by
      apply sum_congr rfl
      intro π hπ
      have hc := card_first S (orderRank π) (orderRank_injective π) 2
      simpa only [sum_boole] using congrArg (fun n : ℕ => (n : ℝ)) hc
    _ = _ := by simp

end ForestBipartite
