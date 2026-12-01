import DirectionA.SeparatedDegeneracy

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def DisjointSavingFamily {G : SimpleGraph V} (M : PerfectPairing G) (F : Finset (SavingTriple V)) : Prop :=
  ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (savingSupport M c) (savingSupport M d)

def SeparatedSavingFamily {G : SimpleGraph V} (M : PerfectPairing G) (F : Finset (SavingTriple V)) : Prop :=
  ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (savingSupport M c) (savingSupport M d) ∧
    ∀ x ∈ savingSupport M c, ∀ y ∈ savingSupport M d, ¬ G.Adj x y

theorem disjoint_saving_target_card {G : SimpleGraph V} (M : PerfectPairing G)
    (F : Finset (SavingTriple V)) (hsep : DisjointSavingFamily M F) :
    (F.biUnion (savingTarget M)).card = 2*F.card := by
  rw [card_biUnion (by
    intro c hc d hd hne
    exact (hsep c hc d hd hne).mono (saving_target_subset_support M c) (saving_target_subset_support M d))]
  have he : (∑ c ∈ F, (savingTarget M c).card) = ∑ _c ∈ F, (2:ℕ) := by
    apply sum_congr rfl
    intro c _
    exact saving_target_card M c
  rw [he]
  simp [Nat.mul_comm]

theorem disjoint_saving_one_per_pair {G : SimpleGraph V} (M : PerfectPairing G)
    (F : Finset (SavingTriple V)) (hvalid : ∀ c ∈ F, SavingWitness M c)
    (hsep : DisjointSavingFamily M F) :
    ∀ v ∈ F.biUnion savingChosen, M.mate v ∉ F.biUnion savingChosen := by
  intro v hv hmv
  obtain ⟨c,hc,hvc⟩ := mem_biUnion.mp hv
  obtain ⟨d,hd,hmd⟩ := mem_biUnion.mp hmv
  by_cases he : c = d
  · subst d
    exact (saving_witness_properties M c (hvalid c hc)).1 v hvc hmd
  · exact disjoint_left.mp (hsep c hc d hd he)
      (saving_chosen_mate_subset_support M c hvc) (saving_chosen_subset_support M d hmd)

theorem disjoint_saving_avoids_targets {G : SimpleGraph V} (M : PerfectPairing G)
    (F : Finset (SavingTriple V)) (hvalid : ∀ c ∈ F, SavingWitness M c)
    (hsep : DisjointSavingFamily M F) :
    Disjoint (F.biUnion savingChosen) (F.biUnion (savingTarget M)) := by
  apply disjoint_left.mpr
  intro v hs hr
  obtain ⟨c,hc,hvc⟩ := mem_biUnion.mp hs
  obtain ⟨d,hd,hvd⟩ := mem_biUnion.mp hr
  by_cases he : c = d
  · subst d
    exact disjoint_left.mp (saving_witness_properties M c (hvalid c hc)).2.1 hvc hvd
  · exact disjoint_left.mp (hsep c hc d hd he)
      (saving_chosen_subset_support M c hvc) (saving_target_subset_support M d hvd)

/-- Actual disjoint matching-pair savings, paid by the actual half deficit.
Local feasibility is proved separately for ordinary k>=1 and independent certificates. -/
theorem separated_saving_dominating {G : SimpleGraph V} (M : PerfectPairing G) (k : ℕ)
    (F : Finset (SavingTriple V)) (hvalid : ∀ c ∈ F, SavingWitness M c)
    (hsep : SeparatedSavingFamily M F) (hlocal : ∀ c ∈ F, DegenerateOn G k (savingChosen c)) :
    ∃ D : Finset V, Dominates G D ∧ DegenerateOn G k D ∧
      2*D.card+2*F.card ≤ Fintype.card V ∧ (F.card:ℝ) ≤ halfDeficit G k := by
  have hdeg := degenerate_biUnion_separated G k F savingChosen hlocal (by
    intro c hc d hd hne x hx y hy
    exact (hsep c hc d hd hne).2 x (saving_chosen_subset_support M c hx)
      y (saving_chosen_subset_support M d hy))
  have hclosed : ∀ v ∈ F.biUnion (savingTarget M), M.mate v ∈ F.biUnion (savingTarget M) := by
    intro v hv
    obtain ⟨c,hc,hvc⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨c,hc,saving_target_closed M c v hvc⟩
  have hdom : ∀ v ∈ F.biUnion (savingTarget M), ∃ s ∈ F.biUnion savingChosen, G.Adj s v := by
    intro v hv
    obtain ⟨c,hc,hvc⟩ := mem_biUnion.mp hv
    obtain ⟨s,hs,hsv⟩ := (saving_witness_properties M c (hvalid c hc)).2.2 v hvc
    exact ⟨s,mem_biUnion.mpr ⟨c,hc,hs⟩,hsv⟩
  obtain ⟨D,_,hDdom,hDdeg,_,hcard⟩ := pairing_forced_avoiding M k
    (F.biUnion savingChosen) (F.biUnion (savingTarget M)) hdeg
    (disjoint_saving_one_per_pair M F hvalid (fun c hc d hd hn => (hsep c hc d hd hn).1)) (disjoint_saving_avoids_targets M F hvalid (fun c hc d hd hn => (hsep c hc d hd hn).1))
    hclosed hdom
  rw [disjoint_saving_target_card M F (fun c hc d hd hn => (hsep c hc d hd hn).1)] at hcard
  have hg : gammaK G k ≤ D.card :=
    gamma_le G (DegenerateOn G k) (exists_degenerate_dominating G k) hDdom hDdeg
  have hcR : 2*(D.card:ℝ)+2*F.card ≤ Fintype.card V := by exact_mod_cast hcard
  have hgR : (gammaK G k:ℝ) ≤ D.card := by exact_mod_cast hg
  refine ⟨D,hDdom,hDdeg,hcard,?_⟩
  unfold halfDeficit
  linarith

theorem separated_ordinary_saving_budget {G : SimpleGraph V} (M : PerfectPairing G) (k : ℕ)
    (hk : 1 ≤ k) (F : Finset (SavingTriple V)) (hvalid : ∀ c ∈ F, SavingWitness M c)
    (hsep : SeparatedSavingFamily M F) :
    ∃ D : Finset V, Dominates G D ∧ DegenerateOn G k D ∧
      2*D.card+2*F.card ≤ Fintype.card V ∧ (F.card:ℝ) ≤ halfDeficit G k := by
  apply separated_saving_dominating M k F hvalid hsep
  intro c _
  apply degenerate_of_card_le_succ
  have hh := saving_chosen_card c
  omega

theorem saving_chosen_independent (G : SimpleGraph V) (c : SavingTriple V)
    (h : ¬ G.Adj c.2.1 c.2.2) : ∀ x ∈ savingChosen c, ∀ y ∈ savingChosen c, ¬ G.Adj x y := by
  intro x hx y hy
  simp only [savingChosen,mem_insert,mem_singleton] at hx hy
  rcases hx with hx | hx <;> subst x <;> rcases hy with hy | hy <;> subst y
  · exact G.loopless.irrefl _
  · exact h
  · exact fun hh => h hh.symm
  · exact G.loopless.irrefl _

theorem separated_independent_saving_budget {G : SimpleGraph V} (M : PerfectPairing G)
    (F : Finset (SavingTriple V)) (hvalid : ∀ c ∈ F, SavingWitness M c)
    (hsep : SeparatedSavingFamily M F) (hind : ∀ c ∈ F, ¬ G.Adj c.2.1 c.2.2) :
    ∃ D : Finset V, Dominates G D ∧ DegenerateOn G 0 D ∧
      2*D.card+2*F.card ≤ Fintype.card V ∧ (F.card:ℝ) ≤ halfDeficit G 0 := by
  apply separated_saving_dominating M 0 F hvalid hsep
  intro c hc
  exact (degenerate_zero_iff_independent G _).mpr (saving_chosen_independent G c (hind c hc))

end DirectionA
