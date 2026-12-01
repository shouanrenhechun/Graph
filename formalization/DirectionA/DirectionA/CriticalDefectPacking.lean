import DirectionA.CriticalSwitchGain

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical
variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]

theorem exists_critical_defect_packing (G : SimpleGraph V) (C : Finset V) (k : ℕ)
    (hk : 1 ≤ k) (w : V → ℝ) (E : Finset ι) (u v : ι → V)
    (hu : ∀ i ∈ E, u i ∈ C) (hv : ∀ i ∈ E, v i ∈ C)
    (hAdj : ∀ i ∈ E, G.Adj (u i) (v i))
    (hdu : ∀ i ∈ E, degreeIn G C (u i) = 2*k+1)
    (hdv : ∀ i ∈ E, degreeIn G C (v i) = 2*k+1)
    (hwu : ∀ i ∈ E, w (u i) = 1) (hwv : ∀ i ∈ E, w (v i) = 1)
    (hne : ∀ i ∈ E, closedWithin G C (u i) ≠ closedWithin G C (v i)) :
    ∃ s ⊆ E, PairwiseBlocks s (fun i => swapBlock G C (u i) (v i)) ∧
      (∀ i ∈ E, ∃ j ∈ s, (swapBlock G C (u i) (v i) ∩ swapBlock G C (u j) (v j)).Nonempty) ∧
      (s.card:ℝ)/(4*(2*(k:ℝ)+1)^2) ≤ selectionSurplus G C k w := by
  obtain ⟨s,hsE,hs,hcover⟩ := exists_maximal_block_packing E (fun i => swapBlock G C (u i) (v i))
  refine ⟨s,hsE,hs,?_,?_⟩
  · exact maximal_packing_covers_nonempty E s _ hcover (fun i _ => ⟨u i,mem_insert_self _ _⟩)
  · have hl : (∑ _i ∈ s, 1/(4*(2*(k:ℝ)+1)^2)) ≤
        ∑ i ∈ s, graphPrefixIntegral G C k w (u i) (v i) /
          ((swapBlock G C (u i) (v i)).card:ℝ) := by
      apply sum_le_sum
      intro i hi
      exact critical_nontwin_graph_gain G C k hk w (hu i (hsE hi)) (hv i (hsE hi))
        (hAdj i (hsE hi)) (hdu i (hsE hi)) (hdv i (hsE hi))
        (hwu i (hsE hi)) (hwv i (hsE hi)) (hne i (hsE hi))
    have hb := disjoint_graph_gain_budget G C k w s u v
      (fun i hi => hu i (hsE hi)) (fun i hi => hv i (hsE hi))
      (fun i hi => hAdj i (hsE hi)) hs
    simpa only [sum_const,nsmul_eq_mul,mul_one_div] using hl.trans hb

theorem critical_candidate_deletion_budget {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hk : 1 ≤ k) (S : Finset V) (hS : S ⊆ K.C)
    (hD : ∀ x ∈ S, degreeIn G S x ≤ 2*k+1)
    (E : Finset ι) (u v : ι → V)
    (hu : ∀ i ∈ E, u i ∈ K.C) (hv : ∀ i ∈ E, v i ∈ K.C)
    (hAdj : ∀ i ∈ E, G.Adj (u i) (v i))
    (hdu : ∀ i ∈ E, degreeIn G K.C (u i) = 2*k+1)
    (hdv : ∀ i ∈ E, degreeIn G K.C (v i) = 2*k+1)
    (hwu : ∀ i ∈ E, (K.part (u i)).card = 2)
    (hwv : ∀ i ∈ E, (K.part (v i)).card = 2)
    (hne : ∀ i ∈ E, closedWithin G K.C (u i) ≠ closedWithin G K.C (v i))
    (hblock : ∀ i ∈ E, swapBlock G K.C (u i) (v i) ⊆ S)
    (hA : ∀ x ∈ candidateEndpoints E u v, (K.part x).card+1 ≤ 3) :
    ((ownedCoreDeletion K (candidateEndpoints E u v)).card:ℝ) ≤
      12*radiusThreeCost (2*k+1)*(2*(k:ℝ)+1)^2*selectionGap K k := by
  obtain ⟨s,hsE,hdis,hcover,hb⟩ := exists_critical_defect_packing G K.C k hk
    (fun c => (K.part c).card-(1:ℝ)) E u v hu hv hAdj hdu hdv
    (fun i hi => by rw [hwu i hi]; norm_num) (fun i hi => by rw [hwv i hi]; norm_num) hne
  change (s.card:ℝ)/(4*(2*(k:ℝ)+1)^2) ≤ selectionGap K k at hb
  have ht := (div_le_iff₀ (by positivity : 0 < 4*(2*(k:ℝ)+1)^2)).mp hb
  have hc := packing_endpoints_card_bound_restrict G K.C S hS (2*k+1) (by omega) hD
    E s hsE u v hAdj hblock hcover
  have ho : ((ownedCoreDeletion K (candidateEndpoints E u v)).card:ℝ) ≤
      3*(candidateEndpoints E u v).card := by exact_mod_cast ownedCoreDeletion_card K _ 3 hA
  have hr := radiusThreeCost_nonneg (2*k+1) (by omega)
  have hm := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 3*radiusThreeCost (2*k+1))
  have hh := mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 3)
  nlinarith

theorem critical_eligible_deletion_bound {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hk : 1 ≤ k) :
    ((ownedCoreDeletion K (candidateEndpoints (eligibleDefectEdges G K.C (criticalGoodCores K k))
      Prod.fst Prod.snd)).card:ℝ) ≤
      12*radiusThreeCost (2*k+1)*(2*(k:ℝ)+1)^2*selectionGap K k := by
  let S := criticalGoodCores K k
  let E := eligibleDefectEdges G K.C S
  have hS : S ⊆ K.C := filter_subset _ _
  have he : ∀ e ∈ E, e.1 ∈ K.C ∧ e.2 ∈ K.C ∧ G.Adj e.1 e.2 ∧
      closedWithin G K.C e.1 ≠ closedWithin G K.C e.2 ∧ swapBlock G K.C e.1 e.2 ⊆ S :=
    fun e he => (mem_eligibleDefectEdges G K.C S e).mp he
  have hgu : ∀ e ∈ E, e.1 ∈ S := fun e he' => (he e he').2.2.2.2 (mem_insert_self _ _)
  have hgv : ∀ e ∈ E, e.2 ∈ S := fun e he' => (he e he').2.2.2.2 (mem_insert_of_mem (mem_insert_self _ _))
  apply critical_candidate_deletion_budget K k hk S hS
    (fun x hx => (degreeIn_subset G K.C S hS x).trans (by rw [(mem_filter.mp hx).2.2]))
    E Prod.fst Prod.snd (fun e he' => (he e he').1) (fun e he' => (he e he').2.1)
    (fun e he' => (he e he').2.2.1)
    (fun e he' => (mem_filter.mp (hgu e he')).2.2)
    (fun e he' => (mem_filter.mp (hgv e he')).2.2)
    (fun e he' => (mem_filter.mp (hgu e he')).2.1)
    (fun e he' => (mem_filter.mp (hgv e he')).2.1)
    (fun e he' => (he e he').2.2.2.1) (fun e he' => (he e he').2.2.2.2)
  intro x hx
  obtain ⟨e,he',hx⟩ := mem_biUnion.mp hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl
  · rw [(mem_filter.mp (hgu e he')).2.1]
  · rw [(mem_filter.mp (hgv e he')).2.1]

end DirectionA
