import DominationTransfer.Isolates
import DirectionA.CoronaOptima

namespace DirectionA
open Finset ForestBipartite DominationTransfer
variable {V : Type*} [Fintype V] [DecidableEq V]

def leafAdj (H : SimpleGraph V) : V × Bool → V × Bool → Prop
  | (v, false), (w, false) => H.Adj v w
  | (v, false), (w, true) => v = w
  | (v, true), (w, false) => v = w
  | (_, true), (_, true) => False

/-- The single-leaf corona of an arbitrary base graph, including isolates. -/
def leafCorona (H : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj := leafAdj H
  symm := ⟨by
    rintro ⟨v, x⟩ ⟨w, y⟩
    cases x <;> cases y <;> simp [leafAdj, eq_comm, H.adj_comm]⟩
  loopless := ⟨by
    rintro ⟨v, x⟩
    cases x
    · exact H.loopless.irrefl v
    · exact id⟩

noncomputable def leafSet (T : Finset V) : Finset (V × Bool) :=
  (T.image fun v => (v, false)) ∪ ((univ \ T).image fun v => (v, true))

@[simp] theorem mem_leafSet_core (T : Finset V) (v : V) :
    (v, false) ∈ leafSet T ↔ v ∈ T := by classical simp [leafSet]

@[simp] theorem mem_leafSet_leaf (T : Finset V) (v : V) :
    (v, true) ∈ leafSet T ↔ v ∉ T := by classical simp [leafSet]

theorem card_leafSet (T : Finset V) : (leafSet T).card = Fintype.card V := by
  classical
  have hd : Disjoint (T.image fun v => (v, false)) ((univ \ T).image fun v => (v, true)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
    obtain ⟨w, hw, he⟩ := mem_image.mp hy
    have hb := congrArg Prod.snd he
    cases hb
  rw [leafSet, card_union_of_disjoint hd,
    card_image_of_injective _ (by intro v w he; exact congrArg Prod.fst he),
    card_image_of_injective _ (by intro v w he; exact congrArg Prod.fst he),
    card_sdiff_of_subset (subset_univ T), card_univ]
  have ht : T.card ≤ Fintype.card V := by exact card_le_univ T
  omega

theorem leafSet_dominates (H : SimpleGraph V) (T : Finset V) :
    Dominates (leafCorona H) (leafSet T) := by
  rintro ⟨v, x⟩ hv
  cases x
  · have hh : v ∉ T := by simpa using hv
    exact ⟨(v, true), by simp [hh], rfl⟩
  · have hh : v ∈ T := Classical.not_not.mp (by simpa using hv)
    exact ⟨(v, false), by simp [hh], rfl⟩

theorem leafSet_forced (H : SimpleGraph V) {D : Finset (V × Bool)}
    (hD : Dominates (leafCorona H) D) :
    leafSet ((univ : Finset V).filter fun v => (v, false) ∈ D) ⊆ D := by
  classical
  rintro ⟨v, x⟩ hv
  cases x
  · simpa using hv
  · have hc : (v, false) ∉ D := by simpa using hv
    by_contra hl
    obtain ⟨⟨w, y⟩, hw, hadj⟩ := hD (v, true) hl
    cases y
    · have he : w = v := hadj
      subst w
      exact hc hw
    · exact hadj

theorem leafSet_degenerate_iff (H : SimpleGraph V) (k : ℕ) (T : Finset V) :
    DegenerateOn (leafCorona H) k (leafSet T) ↔ DegenerateOn H k T := by
  classical
  have hinj : Function.Injective (fun v : V => (v, false)) := by
    intro v w he
    exact congrArg Prod.fst he
  have hadj : ∀ v w, (leafCorona H).Adj (v, false) (w, false) ↔ H.Adj v w := by intros; rfl
  constructor
  · intro hD S hST hSne
    have hsub : S.image (fun v => (v, false)) ⊆ leafSet T := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      exact (mem_leafSet_core T v).mpr (hST hv)
    obtain ⟨⟨v, b⟩, hv, hdeg⟩ := hD _ hsub (hSne.image _)
    obtain ⟨w, hw, he⟩ := mem_image.mp hv
    have hvw : w = v := congrArg Prod.fst he
    have hbf : false = b := congrArg Prod.snd he
    subst v
    subst b
    refine ⟨w, hw, ?_⟩
    rwa [degreeIn_image H (leafCorona H) _ hinj hadj S w] at hdeg
  · intro hT
    have hcore := degenerate_image H (leafCorona H) _ hinj hadj k T hT
    apply degenerate_union_independent hcore
    · rintro ⟨v, x⟩ hv ⟨w, y⟩ hw hadj
      obtain ⟨i, hi, he⟩ := mem_image.mp hv
      obtain ⟨j, hj, hf⟩ := mem_image.mp hw
      cases he
      cases hf
      exact hadj
    · intro x hx y hy hadj
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
      have he : v = w := hadj
      exact (mem_sdiff.mp hw).2 (he ▸ hv)

theorem leafCorona_gamma (H : SimpleGraph V) (k : ℕ) :
    gammaK (leafCorona H) k = Fintype.card V := by
  classical
  have hdeg : DegenerateOn (leafCorona H) k (leafSet (∅ : Finset V)) :=
    (leafSet_degenerate_iff H k ∅).mpr (degenerate_empty H k)
  have hupper := gamma_le (leafCorona H) (DegenerateOn (leafCorona H) k)
    (exists_degenerate_dominating _ k) (leafSet_dominates H ∅) hdeg
  obtain ⟨D, hD, _, hc⟩ := gamma_spec (leafCorona H) (DegenerateOn (leafCorona H) k)
    (exists_degenerate_dominating _ k)
  have hlower := card_le_card (leafSet_forced H hD)
  rw [card_leafSet] at hupper hlower
  change gammaK (leafCorona H) k ≤ Fintype.card V at hupper
  change D.card = gammaK (leafCorona H) k at hc
  omega

/-- The single-leaf part of A4.5, with all minimum dominating sets. -/
theorem leafCorona_all_optima (H : SimpleGraph V) (k : ℕ) (D : Finset (V × Bool)) :
    (Dominates (leafCorona H) D ∧ DegenerateOn (leafCorona H) k D ∧
      D.card = gammaK (leafCorona H) k) ↔
    ∃ T : Finset V, DegenerateOn H k T ∧ D = leafSet T := by
  classical
  rw [leafCorona_gamma]
  constructor
  · rintro ⟨hD, hdeg, hc⟩
    let T := (univ : Finset V).filter fun v => (v, false) ∈ D
    have he : leafSet T = D := eq_of_subset_of_card_le (leafSet_forced H hD)
      (by rw [card_leafSet, hc])
    exact ⟨T, (leafSet_degenerate_iff H k T).mp (he.symm ▸ hdeg), he.symm⟩
  · rintro ⟨T, hT, rfl⟩
    exact ⟨leafSet_dominates H T, (leafSet_degenerate_iff H k T).mpr hT, card_leafSet T⟩

end DirectionA
