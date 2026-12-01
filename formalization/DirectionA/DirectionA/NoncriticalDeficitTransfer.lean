import DirectionA.OrdinaryDeficit

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem noncritical_probability_margin (Δ k d : ℕ) (hΔ : 2 ≤ Δ) (hhalf : Δ ≤ 2*k+2)
    (hd : d+1 ≤ Δ-1) : 1 ≤ 2*((Δ:ℝ)-1)*(selectionProbability k d-1/2) := by
  have hΔR : (2:ℝ) ≤ Δ := by exact_mod_cast hΔ
  by_cases hdk : d ≤ k
  · rw [probability_small k d hdk]
    linarith
  · rw [probability_large k d (by omega)]
    have hdR : (d:ℝ)+1 ≤ (Δ:ℝ)-1 := by
      have hh : d+2 ≤ Δ := by omega
      have hhR : (d:ℝ)+2 ≤ Δ := by exact_mod_cast hh
      linarith
    have hkR : (Δ:ℝ) ≤ 2*k+2 := by exact_mod_cast hhalf
    have hp : 0 ≤ ((k:ℝ)+1)/((d:ℝ)+1) := by positivity
    have he : (((k:ℝ)+1)/((d:ℝ)+1))*((d:ℝ)+1) = (k:ℝ)+1 := by
      field_simp
    have hm := mul_le_mul_of_nonneg_left hdR hp
    nlinarith

theorem noncritical_weight_localLoss (Δ k a d : ℕ) (hΔ : 2 ≤ Δ) (hhalf : Δ ≤ 2*k+2)
    (ha : 1 ≤ a) (hd : d+a ≤ Δ) :
    (a:ℝ)-1 ≤ 2*((Δ:ℝ)-1)*localLoss Δ k a d := by
  rw [localLoss_half_factor Δ k a d (by omega)]
  by_cases he : a = 1
  · subst a
    norm_num
  · have hmargin := noncritical_probability_margin Δ k d hΔ hhalf (by omega)
    have hw : 0 ≤ (a:ℝ)-1 := by
      have haR : (1:ℝ) ≤ a := by exact_mod_cast ha
      linarith
    have hh := mul_le_mul_of_nonneg_left hmargin hw
    nlinarith

theorem noncritical_allocation_weight_budget {G : SimpleGraph V} (K : Allocation G)
    (Δ k : ℕ) (hΔ : 2 ≤ Δ) (hhalf : Δ ≤ 2*k+2) (hMax : MaxDegreeLE G Δ) :
    (Fintype.card V:ℝ)-2*K.C.card ≤ 2*((Δ:ℝ)-1)*halfDeficit G k := by
  have hl : (∑ v ∈ K.C, ((K.part v).card-(1:ℝ))) ≤
      2*((Δ:ℝ)-1)*(∑ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v)) := by
    rw [mul_sum]
    apply sum_le_sum
    intro v hv
    exact noncritical_weight_localLoss Δ k _ _ hΔ hhalf (card_pos.mpr (K.part_nonempty v hv))
      (K.local_degree_bound Δ hMax v hv)
  have hb := half_allocation_budget K Δ k (by omega)
  have hs := selectionGap_nonneg K k
  have hfac : 0 ≤ 2*((Δ:ℝ)-1) := by
    have hh : (2:ℝ) ≤ Δ := by exact_mod_cast hΔ
    linarith
  have hm := mul_le_mul_of_nonneg_left (by linarith [hb,hs] :
    (∑ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v)) ≤ halfDeficit G k) hfac
  rw [allocation_weight_sum] at hl
  exact hl.trans hm

/-- Paper H.11's actual graph deficit transfer, before the independent
ordinary-domination deletion theorem is applied. -/
theorem noncritical_ordinary_deficit_transfer (G : SimpleGraph V) (Δ k : ℕ)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G Δ) (hΔ : 2 ≤ Δ) (hhalf : Δ ≤ 2*k+2) :
    ordinaryDeficit G ≤ ((Δ:ℝ)-1)*halfDeficit G k := by
  obtain ⟨K,hK⟩ := exists_least_edge_allocation G hno
  have hb := noncritical_allocation_weight_budget K Δ k hΔ hhalf hMax
  rw [minimum_core_card_eq_gammaOrd hK.1] at hb
  unfold ordinaryDeficit
  linarith

theorem near_half_ordinary_deficit_transfer (G : SimpleGraph V) (Δ k : ℕ)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G Δ) (hΔ : 2 ≤ Δ) (hhalf : Δ ≤ 2*k+2)
    (ε : ℝ) (hnear : (1/2-ε)*(Fintype.card V:ℝ) ≤ gammaK G k) :
    ordinaryDeficit G ≤ ((Δ:ℝ)-1)*ε*Fintype.card V := by
  have ht := noncritical_ordinary_deficit_transfer G Δ k hno hMax hΔ hhalf
  have hb : halfDeficit G k ≤ ε*Fintype.card V := by unfold halfDeficit; nlinarith
  have hfac : 0 ≤ (Δ:ℝ)-1 := by
    have hh : (2:ℝ) ≤ Δ := by exact_mod_cast hΔ
    linarith
  have hm := mul_le_mul_of_nonneg_left hb hfac
  exact ht.trans (by simpa only [mul_assoc] using hm)

end DirectionA
