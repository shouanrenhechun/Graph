import DirectionA.PackedSavingBudget

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def SavingConflict {G : SimpleGraph V} (M : PerfectPairing G) (c d : SavingTriple V) : Prop :=
  ¬ (Disjoint (savingSupport M c) (savingSupport M d) ∧
    ∀ x ∈ savingSupport M c, ∀ y ∈ savingSupport M d, ¬ G.Adj x y)

theorem saving_pair_compatible_symm {G : SimpleGraph V} (M : PerfectPairing G) (c d : SavingTriple V)
    (h : Disjoint (savingSupport M c) (savingSupport M d) ∧
      ∀ x ∈ savingSupport M c, ∀ y ∈ savingSupport M d, ¬ G.Adj x y) :
    Disjoint (savingSupport M d) (savingSupport M c) ∧
      ∀ x ∈ savingSupport M d, ∀ y ∈ savingSupport M c, ¬ G.Adj x y :=
  ⟨h.1.symm,fun x hx y hy hxy => h.2 y hy x hx hxy.symm⟩

theorem savingConflict_iff {G : SimpleGraph V} (M : PerfectPairing G) (c d : SavingTriple V) :
    SavingConflict M c d ↔ ¬ Disjoint (savingSupport M c) (savingSupport M d) ∨
      ∃ x ∈ savingSupport M c, ∃ y ∈ savingSupport M d, G.Adj x y := by
  unfold SavingConflict
  push Not
  constructor
  · intro h
    by_cases hd : Disjoint (savingSupport M c) (savingSupport M d)
    · exact Or.inr (h hd)
    · exact Or.inl hd
  · intro h hd
    rcases h with hn | he
    · exact (hn hd).elim
    · exact he

/-- A finite maximum separated packing exists. Every candidate is either
selected or overlaps/is adjacent to a selected support, a genuine coverage claim. -/
theorem exists_separated_saving_packing {G : SimpleGraph V} (M : PerfectPairing G)
    (T : Finset (SavingTriple V)) :
    ∃ F : Finset (SavingTriple V), F ⊆ T ∧ SeparatedSavingFamily M F ∧
      ∀ c ∈ T, ∃ d ∈ F, c = d ∨ SavingConflict M c d := by
  let opts := T.powerset.filter (SeparatedSavingFamily M)
  have he : (∅ : Finset (SavingTriple V)) ∈ opts := by simp [opts,SeparatedSavingFamily]
  obtain ⟨F,hF,hmax⟩ := opts.exists_max_image Finset.card ⟨∅,he⟩
  obtain ⟨hFT,hsep⟩ := mem_filter.mp hF
  have hsub := mem_powerset.mp hFT
  refine ⟨F,hsub,hsep,?_⟩
  intro c hc
  by_cases hcF : c ∈ F
  · exact ⟨c,hcF,Or.inl rfl⟩
  · by_contra hn
    have hcomp : ∀ d ∈ F, Disjoint (savingSupport M c) (savingSupport M d) ∧
        ∀ x ∈ savingSupport M c, ∀ y ∈ savingSupport M d, ¬ G.Adj x y := by
      intro d hd
      by_contra hh
      exact hn ⟨d,hd,Or.inr hh⟩
    have hnew : SeparatedSavingFamily M (insert c F) := by
      intro x hx y hy hxy
      rcases mem_insert.mp hx with hx | hx
      · subst x
        rcases mem_insert.mp hy with hy | hy
        · exact (hxy hy.symm).elim
        · exact hcomp y hy
      · rcases mem_insert.mp hy with hy | hy
        · subst y
          exact saving_pair_compatible_symm M c x (hcomp x hx)
        · exact hsep x hx y hy hxy
    have hm : insert c F ∈ opts := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hc hsub),hnew⟩
    have hh := hmax (insert c F) hm
    rw [card_insert_of_notMem hcF] at hh
    omega

theorem exists_ordinary_saving_packing {G : SimpleGraph V} (M : PerfectPairing G) (k : ℕ)
    (hk : 1 ≤ k) (T : Finset (SavingTriple V)) (hvalid : ∀ c ∈ T, SavingWitness M c) :
    ∃ F : Finset (SavingTriple V), F ⊆ T ∧ SeparatedSavingFamily M F ∧
      (∀ c ∈ T, ∃ d ∈ F, c = d ∨ SavingConflict M c d) ∧
      ∃ D : Finset V, Dominates G D ∧ DegenerateOn G k D ∧
        2*D.card+2*F.card ≤ Fintype.card V ∧ (F.card:ℝ) ≤ halfDeficit G k := by
  obtain ⟨F,hFT,hsep,hcover⟩ := exists_separated_saving_packing M T
  exact ⟨F,hFT,hsep,hcover,separated_ordinary_saving_budget M k hk F
    (fun c hc => hvalid c (hFT hc)) hsep⟩

theorem exists_independent_saving_packing {G : SimpleGraph V} (M : PerfectPairing G)
    (T : Finset (SavingTriple V)) (hvalid : ∀ c ∈ T, SavingWitness M c)
    (hind : ∀ c ∈ T, ¬ G.Adj c.2.1 c.2.2) :
    ∃ F : Finset (SavingTriple V), F ⊆ T ∧ SeparatedSavingFamily M F ∧
      (∀ c ∈ T, ∃ d ∈ F, c = d ∨ SavingConflict M c d) ∧
      ∃ D : Finset V, Dominates G D ∧ DegenerateOn G 0 D ∧
        2*D.card+2*F.card ≤ Fintype.card V ∧ (F.card:ℝ) ≤ halfDeficit G 0 := by
  obtain ⟨F,hFT,hsep,hcover⟩ := exists_separated_saving_packing M T
  exact ⟨F,hFT,hsep,hcover,separated_independent_saving_budget M F
    (fun c hc => hvalid c (hFT hc)) hsep (fun c hc => hind c (hFT hc))⟩

end DirectionA
