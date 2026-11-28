import ForestBipartite.Budget

namespace ForestBipartite
open Finset
open scoped BigOperators

abbrev CoronaVertex (k a : ℕ) := Fin k × Option (Fin a)

def coronaAdj {k a : ℕ} : CoronaVertex k a → CoronaVertex k a → Prop
  | (i, none), (j, none) => i ≠ j
  | (i, none), (j, some _) => i = j
  | (i, some _), (j, none) => i = j
  | (_, some _), (_, some _) => False

def corona (k a : ℕ) : SimpleGraph (CoronaVertex k a) where
  Adj := coronaAdj
  symm := ⟨by
    rintro ⟨i, x⟩ ⟨j, y⟩
    cases x <;> cases y <;> simp [coronaAdj, eq_comm]⟩
  loopless := ⟨by
    rintro ⟨i, x⟩
    cases x <;> simp [coronaAdj]⟩

theorem corona_order (k a : ℕ) : Fintype.card (CoronaVertex k a) = k * (a + 1) := by
  simp [CoronaVertex]

theorem corona_no_isolates (k a : ℕ) (ha : 1 ≤ a) : NoIsolates (corona k a) := by
  rintro ⟨i, x⟩
  cases x with
  | none => exact ⟨(i, some ⟨0, by omega⟩), rfl⟩
  | some j => exact ⟨(i, none), rfl⟩

theorem corona_core_degree (k a : ℕ) (i : Fin k) :
    degreeIn (corona k a) univ (i, none) = k - 1 + a := by
  classical
  have heq : neighbors (corona k a) univ (i, none) =
      ((univ.erase i).image fun j : Fin k => (j, (none : Option (Fin a)))) ∪
      ((univ : Finset (Fin a)).image fun j => (i, some j)) := by
    ext v
    rcases v with ⟨j, x⟩
    simp only [neighbors, mem_filter, mem_univ, true_and]
    cases x <;> simp [corona, coronaAdj, eq_comm]
  have hdis : Disjoint
      ((univ.erase i).image fun j : Fin k => (j, (none : Option (Fin a))))
      ((univ : Finset (Fin a)).image fun j => (i, some j)) := by
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    obtain ⟨l, hl, hEq⟩ := mem_image.mp hw
    have hh := congrArg (fun z : CoronaVertex k a => z.2) hEq
    cases hh
  unfold degreeIn
  rw [heq, card_union_of_disjoint hdis]
  rw [card_image_of_injective _ (by intro x y h; exact congrArg Prod.fst h)]
  rw [card_image_of_injective _ (by
    intro x y h
    exact Option.some.inj (congrArg Prod.snd h))]
  simp

theorem corona_leaf_degree (k a : ℕ) (i : Fin k) (j : Fin a) :
    degreeIn (corona k a) univ (i, some j) = 1 := by
  classical
  have heq : neighbors (corona k a) univ (i, some j) = {(i, none)} := by
    ext v
    rcases v with ⟨l, x⟩
    simp only [neighbors, mem_filter, mem_univ, true_and]
    cases x <;> simp [corona, coronaAdj, eq_comm]
  unfold degreeIn
  rw [heq, card_singleton]

theorem corona_max_degree (k a : ℕ) (hk : 2 ≤ k) :
    MaxDegreeLE (corona k a) (k - 1 + a) ∧
      ∃ v, degreeIn (corona k a) univ v = k - 1 + a := by
  constructor
  · rintro ⟨i, x⟩
    cases x with
    | none => rw [corona_core_degree]
    | some j => rw [corona_leaf_degree]; omega
  · exact ⟨(⟨0, by omega⟩, none), corona_core_degree _ _ _⟩

theorem corona_connected (k a : ℕ) (hk : 1 ≤ k) : (corona k a).Connected := by
  letI : Nonempty (CoronaVertex k a) := ⟨(⟨0, by omega⟩, none)⟩
  have hcore : ∀ v : CoronaVertex k a, (corona k a).Reachable v (v.1, none) := by
    rintro ⟨i, x⟩
    cases x with
    | none => exact SimpleGraph.Reachable.refl _
    | some j => exact SimpleGraph.Adj.reachable (by rfl)
  refine ⟨?_⟩
  intro u v
  have hmiddle : (corona k a).Reachable (u.1, none) (v.1, none) := by
    by_cases huv : u.1 = v.1
    · rw [huv]
    · exact SimpleGraph.Adj.reachable huv
  exact (hcore u).trans (hmiddle.trans (hcore v).symm)

noncomputable def coronaSet (k a : ℕ) (T : Finset (Fin k)) : Finset (CoronaVertex k a) := by
  classical
  exact (T.image fun i => (i, none)) ∪
    (((univ \ T) ×ˢ (univ : Finset (Fin a))).image fun p => (p.1, some p.2))

@[simp] theorem mem_coronaSet_core (k a : ℕ) (T : Finset (Fin k)) (i : Fin k) :
    (i, none) ∈ coronaSet k a T ↔ i ∈ T := by
  classical
  simp [coronaSet]

@[simp] theorem mem_coronaSet_leaf (k a : ℕ) (T : Finset (Fin k)) (i : Fin k) (j : Fin a) :
    (i, some j) ∈ coronaSet k a T ↔ i ∉ T := by
  classical
  simp [coronaSet]

theorem card_coronaSet (k a : ℕ) (T : Finset (Fin k)) :
    (coronaSet k a T).card = T.card + (k - T.card) * a := by
  classical
  unfold coronaSet
  have hd : Disjoint (T.image fun i => (i, (none : Option (Fin a))))
      (((univ \ T) ×ˢ (univ : Finset (Fin a))).image fun p => (p.1, some p.2)) := by
    apply disjoint_left.mpr
    intro v hv hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    obtain ⟨p, hp, he⟩ := mem_image.mp hw
    have hh := congrArg (fun z : CoronaVertex k a => z.2) he
    cases hh
  rw [card_union_of_disjoint hd]
  rw [card_image_of_injective _ (by intro x y h; exact congrArg Prod.fst h)]
  rw [card_image_of_injective _ (by
    intro (x : Fin k × Fin a) (y : Fin k × Fin a) h
    apply Prod.ext
    · exact congrArg (fun z : CoronaVertex k a => z.1) h
    · exact Option.some.inj (congrArg (fun z : CoronaVertex k a => z.2) h))]
  rw [card_product, card_sdiff_of_subset (subset_univ T)]
  simp

theorem selected_core_le_two (k a : ℕ) {D : Finset (CoronaVertex k a)}
    (hbip : BipartiteOn (corona k a) D) :
    ((univ : Finset (Fin k)).filter fun i => (i, none) ∈ D).card ≤ 2 := by
  classical
  let T := (univ : Finset (Fin k)).filter fun i => (i, none) ∈ D
  obtain ⟨colour⟩ := hbip
  let f : T → Fin 2 := fun i => colour ⟨(i.val, none), (mem_filter.mp i.property).2⟩
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hn
    have hij : i.val ≠ j.val := fun h => hn (Subtype.ext h)
    have hadj : (corona k a).Adj (i.val, none) (j.val, none) := hij
    exact colour.valid (v := ⟨(i.val, none), (mem_filter.mp i.property).2⟩)
      (w := ⟨(j.val, none), (mem_filter.mp j.property).2⟩) hadj he
  have hc := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_coe, Fintype.card_fin] using hc

theorem coronaSet_subset_of_dominates (k a : ℕ) {D : Finset (CoronaVertex k a)}
    (hdom : Dominates (corona k a) D) :
    coronaSet k a ((univ : Finset (Fin k)).filter fun i => (i, none) ∈ D) ⊆ D := by
  classical
  rintro ⟨i, x⟩ hv
  cases x with
  | none => simpa using hv
  | some j =>
    have hcore : (i, none) ∉ D := by simpa using hv
    by_contra hleaf
    obtain ⟨⟨l, y⟩, hmem, hadj⟩ := hdom (i, some j) hleaf
    cases y with
    | none =>
      have hli : l = i := hadj
      subst l
      exact hcore hmem
    | some z => exact hadj

theorem corona_lower (k a : ℕ) (hk : 2 ≤ k) (ha : 1 ≤ a)
    {D : Finset (CoronaVertex k a)} (hD : BipartiteDominating (corona k a) D) :
    2 + a * (k - 2) ≤ D.card := by
  classical
  let T := (univ : Finset (Fin k)).filter fun i => (i, none) ∈ D
  have hT : T.card ≤ 2 := selected_core_le_two k a hD.2
  have hsub := coronaSet_subset_of_dominates k a hD.1
  have hc := card_le_card hsub
  rw [card_coronaSet] at hc
  change T.card + (k - T.card) * a ≤ D.card at hc
  have ht : T.card ≤ k := by omega
  have hdiff : k - T.card = (k - 2) + (2 - T.card) := by omega
  rw [hdiff, add_mul] at hc
  have hsubtwo : T.card + (2 - T.card) = 2 := by omega
  nlinarith

noncomputable def firstTwo (k : ℕ) : Finset (Fin k) :=
  univ.filter fun i => i.val < 2

theorem card_firstTwo (k : ℕ) (hk : 2 ≤ k) : (firstTwo k).card = 2 := by
  classical
  simpa [firstTwo, Fintype.card_subtype] using Fintype.card_fin_lt_of_le hk

theorem corona_witness (k a : ℕ) (hk : 2 ≤ k) :
    ForestDominating (corona k a) (coronaSet k a (firstTwo k)) := by
  classical
  let D := coronaSet k a (firstTwo k)
  constructor
  · rintro ⟨i, x⟩ hv
    cases x with
    | none =>
      have hi : ¬ i.val < 2 := by simpa [D, firstTwo] using hv
      refine ⟨(⟨0, by omega⟩, none), ?_, ?_⟩
      · simp [D, firstTwo]
      · change (⟨0, by omega⟩ : Fin k) ≠ i
        intro he
        have he' := congrArg Fin.val he
        change 0 = i.val at he'
        omega
    | some j =>
      have hi : i.val < 2 := by simpa [D, firstTwo, not_not] using hv
      exact ⟨(i, none), by
        simp only [D, mem_coronaSet_core, firstTwo, mem_filter, mem_univ, true_and]
        exact hi, rfl⟩
  · let rank := orderRank (Fintype.equivFin (CoronaVertex k a))
    apply oneEarlier_forest (orderRank_injective _) (rank := rank)
    rintro ⟨i, v⟩ hv ⟨j, x⟩ hx ⟨l, y⟩ hy hvx hvy hrx hry
    cases v <;> cases x <;> cases y <;>
      simp_all [D, firstTwo, corona, coronaAdj] <;> try omega

end ForestBipartite
