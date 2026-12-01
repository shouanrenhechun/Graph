import DirectionA.SavingPacking

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Ordinary domination only needs disjoint certificate supports; edges
between distinct supports are allowed. No independence restriction is imposed. -/
theorem disjoint_ordinary_saving_budget {G : SimpleGraph V} (M : PerfectPairing G)
    (F : Finset (SavingTriple V)) (hvalid : ∀ c ∈ F, SavingWitness M c)
    (hdis : DisjointSavingFamily M F) :
    ∃ D : Finset V, Dominates G D ∧ 2*D.card+2*F.card ≤ Fintype.card V ∧
      (F.card:ℝ) ≤ ordinaryDeficit G := by
  have hdeg : DegenerateOn G (Fintype.card V) (F.biUnion savingChosen) :=
    degenerate_of_card_le_succ G _ _ ((card_le_univ _).trans (Nat.le_succ _))
  have hclosed : ∀ v ∈ F.biUnion (savingTarget M), M.mate v ∈ F.biUnion (savingTarget M) := by
    intro v hv
    obtain ⟨c,hc,hvc⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨c,hc,saving_target_closed M c v hvc⟩
  have hdom : ∀ v ∈ F.biUnion (savingTarget M), ∃ s ∈ F.biUnion savingChosen, G.Adj s v := by
    intro v hv
    obtain ⟨c,hc,hvc⟩ := mem_biUnion.mp hv
    obtain ⟨s,hs,hsv⟩ := (saving_witness_properties M c (hvalid c hc)).2.2 v hvc
    exact ⟨s,mem_biUnion.mpr ⟨c,hc,hs⟩,hsv⟩
  obtain ⟨D,_,hD,_,_,hcard⟩ := pairing_forced_avoiding M (Fintype.card V)
    (F.biUnion savingChosen) (F.biUnion (savingTarget M)) hdeg
    (disjoint_saving_one_per_pair M F hvalid hdis) (disjoint_saving_avoids_targets M F hvalid hdis)
    hclosed hdom
  rw [disjoint_saving_target_card M F hdis] at hcard
  have hg : gammaOrd G ≤ D.card := gamma_le G (fun _ => True) (exists_ordinary_dominating G) hD trivial
  have hcR : 2*(D.card:ℝ)+2*F.card ≤ Fintype.card V := by exact_mod_cast hcard
  have hgR : (gammaOrd G:ℝ) ≤ D.card := by exact_mod_cast hg
  refine ⟨D,hD,hcard,?_⟩
  unfold ordinaryDeficit
  linarith

theorem exists_disjoint_saving_packing {G : SimpleGraph V} (M : PerfectPairing G)
    (T : Finset (SavingTriple V)) :
    ∃ F : Finset (SavingTriple V), F ⊆ T ∧ DisjointSavingFamily M F ∧
      ∀ c ∈ T, ∃ d ∈ F, c = d ∨ ¬ Disjoint (savingSupport M c) (savingSupport M d) := by
  let opts := T.powerset.filter (DisjointSavingFamily M)
  have he : (∅ : Finset (SavingTriple V)) ∈ opts := by simp [opts,DisjointSavingFamily]
  obtain ⟨F,hF,hmax⟩ := opts.exists_max_image Finset.card ⟨∅,he⟩
  obtain ⟨hFT,hdis⟩ := mem_filter.mp hF
  have hsub := mem_powerset.mp hFT
  refine ⟨F,hsub,hdis,?_⟩
  intro c hc
  by_cases hcF : c ∈ F
  · exact ⟨c,hcF,Or.inl rfl⟩
  · by_contra hn
    have hcomp : ∀ d ∈ F, Disjoint (savingSupport M c) (savingSupport M d) := by
      intro d hd
      by_contra hh
      exact hn ⟨d,hd,Or.inr hh⟩
    have hnew : DisjointSavingFamily M (insert c F) := by
      intro x hx y hy hxy
      rcases mem_insert.mp hx with hx | hx
      · subst x
        rcases mem_insert.mp hy with hy | hy
        · exact (hxy hy.symm).elim
        · exact hcomp y hy
      · rcases mem_insert.mp hy with hy | hy
        · subst y
          exact (hcomp x hx).symm
        · exact hdis x hx y hy hxy
    have hm : insert c F ∈ opts := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hc hsub),hnew⟩
    have hh := hmax (insert c F) hm
    rw [card_insert_of_notMem hcF] at hh
    omega

theorem exists_ordinary_domination_packing {G : SimpleGraph V} (M : PerfectPairing G)
    (T : Finset (SavingTriple V)) (hvalid : ∀ c ∈ T, SavingWitness M c) :
    ∃ F : Finset (SavingTriple V), F ⊆ T ∧ DisjointSavingFamily M F ∧
      (∀ c ∈ T, ∃ d ∈ F, c = d ∨ ¬ Disjoint (savingSupport M c) (savingSupport M d)) ∧
      ∃ D : Finset V, Dominates G D ∧ 2*D.card+2*F.card ≤ Fintype.card V ∧
        (F.card:ℝ) ≤ ordinaryDeficit G := by
  obtain ⟨F,hFT,hdis,hcover⟩ := exists_disjoint_saving_packing M T
  exact ⟨F,hFT,hdis,hcover,disjoint_ordinary_saving_budget M F (fun c hc => hvalid c (hFT hc)) hdis⟩

end DirectionA
