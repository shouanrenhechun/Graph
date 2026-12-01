import DirectionA.HalfRangeClassification

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_ordinary_dominating (G : SimpleGraph V) : ∃ D : Finset V, Dominates G D ∧ True :=
  ⟨univ,by intro v hv; exact (hv (mem_univ _)).elim,trivial⟩

noncomputable def gammaOrd (G : SimpleGraph V) : ℕ := gamma G (fun _ => True) (exists_ordinary_dominating G)

noncomputable def ordinaryDeficit (G : SimpleGraph V) : ℝ :=
  (Fintype.card V : ℝ)/2 - gammaOrd G

theorem minimum_core_card_eq_gammaOrd {G : SimpleGraph V} {C : Finset V}
    (hC : IsMinimumDominatingCore G C) : C.card = gammaOrd G := by
  have hu := gamma_le G (fun _ => True) (exists_ordinary_dominating G) hC.1 trivial
  obtain ⟨D,hd,_,hc⟩ := gamma_spec G (fun _ => True) (exists_ordinary_dominating G)
  have hl := hC.2 D hd
  change gammaOrd G ≤ C.card at hu
  change D.card = gammaOrd G at hc
  omega

theorem allocation_weight_sum {G : SimpleGraph V} (K : Allocation G) :
    (∑ v ∈ K.C, ((K.part v).card-(1:ℝ))) = (Fintype.card V : ℝ)-2*K.C.card := by
  have hq : (∑ v ∈ K.C, ((K.part v).card : ℝ)) = K.Q.card := by exact_mod_cast K.sum_parts
  have hn : K.C.card + K.Q.card = Fintype.card V := by
    rw [← card_union_of_disjoint K.disjoint,K.union_eq,card_univ]
  have hnR : (K.C.card : ℝ) + K.Q.card = Fintype.card V := by exact_mod_cast hn
  rw [sum_sub_distrib,hq]
  simp only [sum_const,nsmul_eq_mul,mul_one]
  linarith

theorem ordinaryDeficit_nonneg (G : SimpleGraph V) (hno : NoIsolates G) : 0 ≤ ordinaryDeficit G := by
  obtain ⟨K,hK⟩ := exists_least_edge_allocation G hno
  have hw : 0 ≤ ∑ v ∈ K.C, ((K.part v).card-(1:ℝ)) := by
    apply sum_nonneg
    intro v hv
    have hc : (1:ℝ) ≤ (K.part v).card := by exact_mod_cast card_pos.mpr (K.part_nonempty v hv)
    linarith
  rw [allocation_weight_sum,minimum_core_card_eq_gammaOrd hK.1] at hw
  unfold ordinaryDeficit
  linarith

end DirectionA
