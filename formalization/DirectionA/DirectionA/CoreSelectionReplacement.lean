import DirectionA.MatchingAverageBudget

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

def CoreOptimum {G : SimpleGraph V} (K : Allocation G) (k : ℕ) (A : Finset V) : Prop :=
  A ⊆ K.C ∧ DegenerateOn G k A ∧
  (∀ v ∈ K.C, v ∉ A → ∃ a ∈ A, G.Adj a v) ∧
  (∑ a ∈ A, ((K.part a).card - (1 : ℝ))) = allocationBeta K k

theorem exists_coreOptimum {G : SimpleGraph V} (K : Allocation G) (k : ℕ) : ∃ A, CoreOptimum K k A :=
  exists_maximum_dominating_core K k

theorem replace_isolated_clique_degenerate (G : SimpleGraph V) (C A B T : Finset V) (k : ℕ)
    (hAC : A ⊆ C) (hA : DegenerateOn G k A) (hTB : T ⊆ B) (hc : T.card = k + 1)
    (hcross : ∀ x ∈ B, ∀ y ∈ C, y ∉ B → ¬ G.Adj x y) :
    DegenerateOn G k ((A \ B) ∪ T) := by
  classical
  intro U hU hUne
  by_cases hn : (U ∩ T).Nonempty
  · obtain ⟨x, hx⟩ := hn
    have hxU := (mem_inter.mp hx).1
    have hxT := (mem_inter.mp hx).2
    refine ⟨x, hxU, ?_⟩
    have hN : neighbors G U x ⊆ T.erase x := by
      intro y hy
      obtain ⟨hyU, hxy⟩ := mem_filter.mp hy
      rcases mem_union.mp (hU hyU) with hyA | hyT
      · exact (hcross x (hTB hxT) y (hAC (mem_sdiff.mp hyA).1) (mem_sdiff.mp hyA).2 hxy).elim
      · exact mem_erase.mpr ⟨Ne.symm hxy.ne, hyT⟩
    have hh := card_le_card hN
    rw [card_erase_of_mem hxT, hc] at hh
    exact hh
  · apply hA U ?_ hUne
    intro x hx
    rcases mem_union.mp (hU hx) with hxA | hxT
    · exact (mem_sdiff.mp hxA).1
    · exact (hn ⟨x, mem_inter.mpr ⟨hx, hxT⟩⟩).elim

/-- Replace the choice in one original isolated clique, keeping the rest
of a beta-optimal dominating core selection fixed. -/
theorem replace_coreOptimum_clique {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (A B T : Finset V) (hA : CoreOptimum K k A) (hBC : B ⊆ K.C)
    (hclique : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → G.Adj x y)
    (hcross : ∀ x ∈ B, ∀ y ∈ K.C, y ∉ B → ¬ G.Adj x y)
    (hconstant : ∀ x ∈ B, ∀ y ∈ B, (K.part x).card = (K.part y).card)
    (hTB : T ⊆ B) (hcard : T.card = k + 1) : CoreOptimum K k ((A \ B) ∪ T) := by
  classical
  let w := fun x => (K.part x).card - (1 : ℝ)
  have hsub : (A \ B) ∪ T ⊆ K.C := union_subset (sdiff_subset.trans hA.1) (hTB.trans hBC)
  have hdeg := replace_isolated_clique_degenerate G K.C A B T k hA.1 hA.2.1 hTB hcard hcross
  have hdom : ∀ v ∈ K.C, v ∉ (A \ B) ∪ T → ∃ a ∈ (A \ B) ∪ T, G.Adj a v := by
    intro v hv hn
    by_cases hvB : v ∈ B
    · obtain ⟨a, ha⟩ := card_pos.mp (by rw [hcard]; omega : 0 < T.card)
      have hav : a ≠ v := by intro he; subst a; exact hn (mem_union_right _ ha)
      exact ⟨a, mem_union_right _ ha, hclique a (hTB ha) v hvB hav⟩
    · have hvA : v ∉ A := fun hh => hn (mem_union_left _ (mem_sdiff.mpr ⟨hh, hvB⟩))
      obtain ⟨a, ha, hav⟩ := hA.2.2.1 v hv hvA
      have haB : a ∉ B := fun hh => hcross a hh v hv hvB hav
      exact ⟨a, mem_union_left _ (mem_sdiff.mpr ⟨ha, haB⟩), hav⟩
  have hdis : Disjoint (A \ B) T := by
    apply disjoint_left.mpr
    intro x hx hxT
    exact (mem_sdiff.mp hx).2 (hTB hxT)
  obtain ⟨b, hb⟩ := card_pos.mp (by rw [hcard]; omega : 0 < T.card)
  have hw0 : 0 ≤ w b := by
    have hh : (1 : ℝ) ≤ (K.part b).card := by exact_mod_cast card_pos.mpr (K.part_nonempty b (hBC (hTB hb)))
    dsimp [w]; linarith
  have hsum (X : Finset V) (hXB : X ⊆ B) : (∑ x ∈ X, w x) = (X.card : ℝ) * w b := by
    calc
      _ = ∑ _x ∈ X, w b := by
        apply sum_congr rfl
        intro x hx
        exact congrArg (fun n : ℕ => (n : ℝ) - 1) (hconstant x (hXB hx) b (hTB hb))
      _ = _ := by simp
  have hsize := degenerate_cliqueBound hA.2.1 (A ∩ B) inter_subset_left (by
    intro x hx y hy hxy
    exact hclique x (mem_inter.mp hx).2 y (mem_inter.mp hy).2 hxy)
  have hsizeR : ((A ∩ B).card : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast hsize
  have hmono : (∑ x ∈ A ∩ B, w x) ≤ ∑ x ∈ T, w x := by
    rw [hsum _ inter_subset_right, hsum T hTB, hcard]
    exact mul_le_mul_of_nonneg_right hsizeR hw0
  have hsplit : (∑ x ∈ A \ B, w x) + (∑ x ∈ A ∩ B, w x) = ∑ x ∈ A, w x := by
    rw [← sum_union (disjoint_sdiff_inter A B), sdiff_union_inter]
  have hweight : (∑ x ∈ (A \ B) ∪ T, w x) = allocationBeta K k := by
    have hmem : (A \ B) ∪ T ∈ feasibleSelections K.C (DegenerateOn G k) := by
      simp only [feasibleSelections, mem_filter, mem_powerset]
      exact ⟨hsub, hdeg⟩
    have hup := Finset.le_sup' (fun F : Finset V => ∑ x ∈ F, w x) hmem
    change _ ≤ allocationBeta K k at hup
    have hold : (∑ x ∈ A, w x) = allocationBeta K k := hA.2.2.2
    rw [sum_union hdis] at hup ⊢
    linarith
  exact ⟨hsub, hdeg, hdom, hweight⟩

end DirectionA
