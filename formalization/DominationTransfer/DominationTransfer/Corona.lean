import DominationTransfer.Bounds
import ForestBipartite.Corona

namespace DominationTransfer
open Finset ForestBipartite
open scoped BigOperators

theorem corona_core_bound (m a k : ℕ) {D : Finset (CoronaVertex m a)}
    (hcl : CliqueBound (corona m a) k D) :
    ((univ : Finset (Fin m)).filter fun i => (i, none) ∈ D).card ≤ k + 1 := by
  classical
  let T := (univ : Finset (Fin m)).filter fun i => (i, none) ∈ D
  let C := T.image fun i => (i, (none : Option (Fin a)))
  have hCD : C ⊆ D := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp hi).2
  have hclique : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → (corona m a).Adj x y := by
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    exact fun he => hxy (by rw [he])
  have hh := hcl C hCD hclique
  have hc : C.card = T.card := card_image_of_injective _ (by
    intro i j he
    exact congrArg Prod.fst he)
  rwa [hc] at hh

theorem corona_lower (m a k : ℕ) (hm : k + 1 ≤ m) (ha : 1 ≤ a)
    {D : Finset (CoronaVertex m a)} (hdom : Dominates (corona m a) D)
    (hcl : CliqueBound (corona m a) k D) :
    k + 1 + a * (m - k - 1) ≤ D.card := by
  classical
  let T := (univ : Finset (Fin m)).filter fun i => (i, none) ∈ D
  have hT : T.card ≤ k + 1 := corona_core_bound m a k hcl
  have hsub := coronaSet_subset_of_dominates m a hdom
  have hc := card_le_card hsub
  rw [card_coronaSet] at hc
  change T.card + (m - T.card) * a ≤ D.card at hc
  have hdiff : m - T.card = (m - k - 1) + (k + 1 - T.card) := by omega
  have hsum : T.card + (k + 1 - T.card) = k + 1 := by omega
  rw [hdiff, add_mul] at hc
  nlinarith

noncomputable def firstCore (m k : ℕ) : Finset (Fin m) := univ.filter fun i => i.val < k + 1

theorem card_firstCore (m k : ℕ) (hm : k + 1 ≤ m) : (firstCore m k).card = k + 1 := by
  classical
  simpa [firstCore, Fintype.card_subtype] using Fintype.card_fin_lt_of_le hm

theorem corona_witness (m a k : ℕ) (hm : k + 1 ≤ m) :
    ∃ D : Finset (CoronaVertex m a), Dominates (corona m a) D ∧
      DegenerateOn (corona m a) k D ∧ D.card = k + 1 + a * (m - k - 1) := by
  classical
  let T := firstCore m k
  let D := coronaSet m a T
  have hcardT : T.card = k + 1 := card_firstCore m k hm
  have hdeg : ∀ v ∈ D, degreeIn (corona m a) D v ≤ k := by
    rintro ⟨i, x⟩ hv
    cases x with
    | none =>
      have hi : i ∈ T := (mem_coronaSet_core m a T i).mp hv
      have heq : neighbors (corona m a) D (i, none) =
          (T.erase i).image (fun j => (j, (none : Option (Fin a)))) := by
        ext v
        rcases v with ⟨j, y⟩
        simp only [neighbors, mem_filter]
        cases y <;> simp [D, corona, coronaAdj, eq_comm, hi, and_comm]
        intro he
        exact he ▸ hi
      unfold degreeIn
      rw [heq, card_image_of_injective _ (by
        intro i j he
        exact congrArg Prod.fst he), card_erase_of_mem hi, hcardT]
      omega
    | some j =>
      have hi : i ∉ T := (mem_coronaSet_leaf m a T i j).mp hv
      have heq : neighbors (corona m a) D (i, some j) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro ⟨l, y⟩ hy
        obtain ⟨hmem, hadj⟩ := mem_filter.mp hy
        cases y with
        | none =>
          have hil : i = l := hadj
          have hl := (mem_coronaSet_core m a T l).mp hmem
          exact hi (hil.symm ▸ hl)
        | some z => exact hadj
      simp [degreeIn, heq]
  refine ⟨D, ?_, ?_, ?_⟩
  · rintro ⟨i, x⟩ hv
    cases x with
    | none =>
      have hi : ¬ i.val < k + 1 := by simpa [D, T, firstCore] using hv
      refine ⟨(⟨0, by omega⟩, none), ?_, ?_⟩
      · simp [D, T, firstCore]
      · change (⟨0, by omega⟩ : Fin m) ≠ i
        intro he
        have hh : 0 = i.val := congrArg Fin.val he
        omega
    | some j =>
      have hi : i ∈ T := by
        have hh : ¬ i ∉ T := by simpa [D] using hv
        exact Classical.not_not.mp hh
      exact ⟨(i, none), (mem_coronaSet_core m a T i).mpr hi, rfl⟩
  · intro S hS hne
    obtain ⟨v, hv⟩ := hne
    refine ⟨v, hv, ?_⟩
    have hs : neighbors (corona m a) S v ⊆ neighbors (corona m a) D v := by
      intro u hu
      exact mem_filter.mpr ⟨hS (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩
    exact (card_le_card hs).trans (hdeg v (hS hv))
  · dsimp [D]
    rw [card_coronaSet, hcardT]
    simp only [Nat.sub_sub, mul_comm]

theorem leaf_corona_witness (m k : ℕ) :
    ∃ D : Finset (CoronaVertex m 1), Dominates (corona m 1) D ∧
      DegenerateOn (corona m 1) k D ∧ D.card = m := by
  classical
  let D := coronaSet m 1 ∅
  have hind : ∀ x ∈ D, ∀ y ∈ D, ¬ (corona m 1).Adj x y := by
    rintro ⟨i, x⟩ hx ⟨j, y⟩ hy hxy
    cases x <;> cases y <;> simp_all [D, corona, coronaAdj]
  refine ⟨D, ?_, ?_, ?_⟩
  · rintro ⟨i, x⟩ hv
    cases x with
    | none => exact ⟨(i, some 0), by simp [D], rfl⟩
    | some j => exact (hv (by simp [D])).elim
  · have hh := degenerate_union_independent (degenerate_empty (corona m 1) k) hind
      (by simp)
    simpa using hh
  · simp [D, card_coronaSet]

theorem leaf_corona_lower (m : ℕ) {D : Finset (CoronaVertex m 1)}
    (hdom : Dominates (corona m 1) D) : m ≤ D.card := by
  classical
  let T := (univ : Finset (Fin m)).filter fun i => (i, none) ∈ D
  have hc := card_le_card (coronaSet_subset_of_dominates m 1 hdom)
  rw [card_coronaSet] at hc
  change T.card + (m - T.card) * 1 ≤ D.card at hc
  have ht : T.card ≤ m := by
    have hh := card_le_card (filter_subset (fun i => (i, none) ∈ D) univ)
    simpa using hh
  omega

end DominationTransfer
