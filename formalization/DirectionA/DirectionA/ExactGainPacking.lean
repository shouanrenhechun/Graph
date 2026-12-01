import DirectionA.ExactGainConstants

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]

theorem disjoint_good_exact_surplus {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (s : Finset ι) (u v : ι → V)
    (hu : ∀ i ∈ s, u i ∈ goodCores K Δ k) (hv : ∀ i ∈ s, v i ∈ goodCores K Δ k)
    (hAdj : ∀ i ∈ s, G.Adj (u i) (v i))
    (hne : ∀ i ∈ s, closedWithin G K.C (u i) ≠ closedWithin G K.C (v i))
    (hdis : PairwiseBlocks s (fun i => swapBlock G K.C (u i) (v i))) :
    (s.card : ℝ) * minimumExactGain Δ k hlarge ≤ selectionGap K k := by
  classical
  have hp := sum_le_sum (fun i hi => good_edge_minimumExactGain K Δ k hlarge (hu i hi) (hv i hi) (hAdj i hi) (hne i hi))
  have hb := disjoint_graph_gain_budget G K.C k (fun x => (K.part x).card - (1 : ℝ)) s u v
    (fun i hi => (mem_goodCores K Δ k _).mp (hu i hi) |>.1)
    (fun i hi => (mem_goodCores K Δ k _).mp (hv i hi) |>.1) hAdj hdis
  change _ ≤ selectionGap K k at hb
  simp only [sum_const, nsmul_eq_mul] at hp
  exact hp.trans hb

theorem exists_defect_packing_exact_budget {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (E : Finset ι) (u v : ι → V)
    (hu : ∀ i ∈ E, u i ∈ goodCores K Δ k) (hv : ∀ i ∈ E, v i ∈ goodCores K Δ k)
    (hAdj : ∀ i ∈ E, G.Adj (u i) (v i))
    (hne : ∀ i ∈ E, closedWithin G K.C (u i) ≠ closedWithin G K.C (v i)) :
    ∃ s ⊆ E, PairwiseBlocks s (fun i => swapBlock G K.C (u i) (v i)) ∧
      (∀ i ∈ E, ∃ j ∈ s, (swapBlock G K.C (u i) (v i) ∩ swapBlock G K.C (u j) (v j)).Nonempty) ∧
      (s.card : ℝ) * minimumExactGain Δ k hlarge ≤ selectionGap K k := by
  obtain ⟨s, hsE, hs, hcover⟩ := exists_maximal_block_packing E (fun i => swapBlock G K.C (u i) (v i))
  refine ⟨s, hsE, hs, ?_, ?_⟩
  · apply maximal_packing_covers_nonempty E s _ hcover
    intro i hi
    exact ⟨u i, mem_insert_self _ _⟩
  · exact disjoint_good_exact_surplus K Δ k hlarge s u v
      (fun i hi => hu i (hsE hi)) (fun i hi => hv i (hsE hi))
      (fun i hi => hAdj i (hsE hi)) (fun i hi => hne i (hsE hi)) hs

/-- Generic positive-gain accounting, retaining the exact coefficient. -/
theorem packing_owned_deletion_with_gain {G : SimpleGraph V} (K : Allocation G) (k D A : ℕ)
    (S : Finset V) (hS : S ⊆ K.C) (hD1 : 1 ≤ D) (hD : ∀ x ∈ S, degreeIn G S x ≤ D)
    (gain : ℝ) (hGain : 0 < gain) (E s : Finset ι) (hs : s ⊆ E) (u v : ι → V)
    (hAdj : ∀ i ∈ E, G.Adj (u i) (v i))
    (hblock : ∀ i ∈ E, swapBlock G K.C (u i) (v i) ⊆ S)
    (hcover : ∀ i ∈ E, ∃ j ∈ s, (swapBlock G K.C (u i) (v i) ∩ swapBlock G K.C (u j) (v j)).Nonempty)
    (hA : ∀ x ∈ candidateEndpoints E u v, (K.part x).card + 1 ≤ A)
    (hbudget : (s.card : ℝ) * gain ≤ selectionGap K k) :
    ((ownedCoreDeletion K (candidateEndpoints E u v)).card : ℝ) ≤
      ((A : ℝ) * radiusThreeCost D / gain) * selectionGap K k := by
  have hc := packing_endpoints_card_bound_restrict G K.C S hS D hD1 hD E s hs u v hAdj hblock hcover
  have ho : ((ownedCoreDeletion K (candidateEndpoints E u v)).card : ℝ) ≤
      (A : ℝ) * (candidateEndpoints E u v).card := by exact_mod_cast ownedCoreDeletion_card K _ A hA
  have ha : 0 ≤ (A : ℝ) := Nat.cast_nonneg _
  have hr := radiusThreeCost_nonneg D hD1
  have hcost : ((ownedCoreDeletion K (candidateEndpoints E u v)).card : ℝ) ≤
      ((A : ℝ) * radiusThreeCost D) * s.card := by
    have hh := mul_le_mul_of_nonneg_left hc ha
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hbudget (mul_nonneg ha hr)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hGain).mpr
  have hh := mul_le_mul_of_nonneg_right hcost hGain.le
  nlinarith

theorem eligible_good_deletion_exact {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) :
    ((ownedCoreDeletion K (candidateEndpoints (eligibleDefectEdges G K.C (goodCores K Δ k))
      Prod.fst Prod.snd)).card : ℝ) ≤ exactExchangeCoefficient Δ k hlarge * selectionGap K k := by
  let S := goodCores K Δ k
  let E := eligibleDefectEdges G K.C S
  have hE : ∀ e ∈ E, e.1 ∈ K.C ∧ e.2 ∈ K.C ∧ G.Adj e.1 e.2 ∧
      closedWithin G K.C e.1 ≠ closedWithin G K.C e.2 ∧ swapBlock G K.C e.1 e.2 ⊆ S :=
    fun e he => (mem_eligibleDefectEdges G K.C S e).mp he
  have hgu : ∀ e ∈ E, e.1 ∈ S := fun e he => (hE e he).2.2.2.2 (mem_insert_self _ _)
  have hgv : ∀ e ∈ E, e.2 ∈ S := fun e he => (hE e he).2.2.2.2 (mem_insert_of_mem (mem_insert_self _ _))
  obtain ⟨s, hs, hdis, hcover, hb⟩ := exists_defect_packing_exact_budget K Δ k hlarge E Prod.fst Prod.snd
    hgu hgv (fun e he => (hE e he).2.2.1) (fun e he => (hE e he).2.2.2.1)
  have hp := good_uniform_parameter_bounds Δ k hlarge
  exact packing_owned_deletion_with_gain K k (goodDegreeBound Δ k) (goodSizeCap Δ k)
    S sdiff_subset (by omega) (good_restricted_degree_bound K Δ k hlarge)
    (minimumExactGain Δ k hlarge) (minimumExactGain_pos Δ k hlarge) E s hs Prod.fst Prod.snd
    (fun e he => (hE e he).2.2.1) (fun e he => (hE e he).2.2.2.2) hcover
    (fun x hx => (good_core_data K Δ k hlarge (eligible_endpoints_good G K.C S hx)).2.2.2) hb

end DirectionA
