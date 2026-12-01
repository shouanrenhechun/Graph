import DirectionA.Budget

namespace DirectionA
open Finset ForestBipartite DominationTransfer

/-- Arbitrary choices of k+1 cores, rather than only the first k+1 cores. -/
theorem coronaSet_feasible (m a k : ℕ) (ha : 1 ≤ a)
    (T : Finset (Fin m)) (hT : T.card ≤ k + 1) :
    Dominates (corona m a) (coronaSet m a T) ∧
      DegenerateOn (corona m a) k (coronaSet m a T) := by
  classical
  let D := coronaSet m a T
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
        cases y <;> simp [D, corona, coronaAdj, eq_comm, and_comm]
        intro he
        exact he ▸ hi
      unfold degreeIn
      rw [heq, card_image_of_injective _ (by
        intro i j he
        exact congrArg Prod.fst he), card_erase_of_mem hi]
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
  constructor
  · rintro ⟨i, x⟩ hv
    cases x with
    | none =>
      have hi : i ∉ T := by simpa [D] using hv
      exact ⟨(i, some ⟨0, by omega⟩), by simp [hi], rfl⟩
    | some j =>
      have hi : i ∈ T := Classical.not_not.mp (by simpa [D] using hv)
      exact ⟨(i, none), by simp [hi], rfl⟩
  · intro S hS hne
    obtain ⟨v, hv⟩ := hne
    refine ⟨v, hv, ?_⟩
    have hs : neighbors (corona m a) S v ⊆ neighbors (corona m a) D v := by
      intro u hu
      exact mem_filter.mpr ⟨hS (mem_filter.mp hu).1, (mem_filter.mp hu).2⟩
    exact (card_le_card hs).trans (hdeg v (hS hv))

theorem coronaSet_injective (m a : ℕ) : Function.Injective (coronaSet m a) := by
  classical
  intro T U he
  ext i
  have hh := congrArg (fun D => (i, (none : Option (Fin a))) ∈ D) he
  simpa using hh

/-- Paper A2.5.3, including the complete description of all optimum sets,
for every corona with a>1 and for every property squeezed as in A1. -/
theorem corona_all_optima (m a k : ℕ) (hm : k + 1 ≤ m) (ha : 2 ≤ a)
    (P : Finset (CoronaVertex m a) → Prop)
    (hL : ∀ D, DegenerateOn (corona m a) k D → P D)
    (hU : ∀ D, P D → CliqueBound (corona m a) k D)
    (hf : ∃ D, Dominates (corona m a) D ∧ P D) (D : Finset (CoronaVertex m a)) :
    (Dominates (corona m a) D ∧ P D ∧ D.card = gamma (corona m a) P hf) ↔
      ∃ T : Finset (Fin m), T.card = k + 1 ∧ D = coronaSet m a T := by
  classical
  rw [corona_gamma m a k hm (by omega) P hL hU hf]
  constructor
  · rintro ⟨hdom, hPD, hc⟩
    let T := (univ : Finset (Fin m)).filter fun i => (i, none) ∈ D
    have ht : T.card ≤ k + 1 := corona_core_bound m a k (hU D hPD)
    have hsub := coronaSet_subset_of_dominates m a hdom
    have hcard := card_le_card hsub
    rw [card_coronaSet] at hcard
    change T.card + (m - T.card) * a ≤ D.card at hcard
    have hd : m - T.card = (m - k - 1) + (k + 1 - T.card) := by omega
    have hh : T.card + (k + 1 - T.card) = k + 1 := by omega
    rw [hd, add_mul, hc] at hcard
    have hT : T.card = k + 1 := by nlinarith
    refine ⟨T, hT, Eq.symm (eq_of_subset_of_card_le hsub ?_)⟩
    rw [card_coronaSet]
    change D.card ≤ T.card + (m - T.card) * a
    rw [hc, hT]
    simp only [Nat.sub_sub, mul_comm]
    exact le_rfl
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨hdom, hdeg⟩ := coronaSet_feasible m a k (by omega) T hT.le
    refine ⟨hdom, hL _ hdeg, ?_⟩
    rw [card_coronaSet, hT]
    simp only [Nat.sub_sub, mul_comm]

noncomputable def optimumSets (m a k : ℕ) : Finset (Finset (CoronaVertex m a)) := by
  classical exact ((univ : Finset (Fin m)).powersetCard (k + 1)).image (coronaSet m a)

theorem mem_optimumSets (m a k : ℕ) (D : Finset (CoronaVertex m a)) :
    D ∈ optimumSets m a k ↔ ∃ T : Finset (Fin m), T.card = k + 1 ∧ D = coronaSet m a T := by
  classical
  simp only [optimumSets, mem_image, mem_powersetCard, subset_univ, true_and]
  constructor <;> rintro ⟨T, hT, he⟩ <;> exact ⟨T, hT, he.symm⟩

theorem number_of_optimum_sets (m a k : ℕ) :
    (optimumSets m a k).card = Nat.choose m (k + 1) := by
  classical
  rw [optimumSets, card_image_of_injective _ (coronaSet_injective m a), card_powersetCard]
  simp

end DirectionA
