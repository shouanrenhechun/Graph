import DirectionA.PairingStabilityDeletion

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def criticalGoodCores {G : SimpleGraph V} (K : Allocation G) (k : ℕ) : Finset V :=
  K.C.filter fun c => (K.part c).card = 2 ∧ degreeIn G K.C c = 2*k+1

noncomputable def criticalBadCores {G : SimpleGraph V} (K : Allocation G) (k : ℕ) : Finset V :=
  K.C.filter fun c => (K.part c).card ≠ 1 ∧ c ∉ criticalGoodCores K k

theorem critical_bad_core_data {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hMax : MaxDegreeLE G (2*k+3)) {c : V} (hc : c ∈ criticalBadCores K k) :
    c ∈ K.C ∧ 2 ≤ (K.part c).card ∧ degreeIn G K.C c ≤ 2*k := by
  obtain ⟨hcC,hc1,hcg⟩ := mem_filter.mp hc
  have hp := card_pos.mpr (K.part_nonempty c hcC)
  have hb := K.local_degree_bound (2*k+3) hMax c hcC
  have ha : 2 ≤ (K.part c).card := by omega
  have hnot : ¬ ((K.part c).card = 2 ∧ degreeIn G K.C c = 2*k+1) :=
    fun hh => hcg (mem_filter.mpr ⟨hcC,hh⟩)
  exact ⟨hcC,ha,by omega⟩

theorem critical_bad_local_margin {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hMax : MaxDegreeLE G (2*k+3)) {c : V} (hc : c ∈ criticalBadCores K k) :
    1 ≤ 2*(2*(k:ℝ)+1)*localLoss (2*k+3) k (K.part c).card (degreeIn G K.C c) := by
  obtain ⟨hcC,ha,hd⟩ := critical_bad_core_data K k hMax hc
  have hm := noncritical_probability_margin (2*k+2) k (degreeIn G K.C c)
    (by omega) (by omega) (by omega)
  have hcast : ((2*k+2:ℕ):ℝ)-1 = 2*(k:ℝ)+1 := by push_cast; ring
  rw [hcast] at hm
  have hw : 1 ≤ ((K.part c).card:ℝ)-1 := by
    have hh : (2:ℝ) ≤ (K.part c).card := by exact_mod_cast ha
    linarith
  have hh := mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ ((K.part c).card:ℝ)-1)
  rw [localLoss_half_factor (2*k+3) k _ _ (by omega)]
  nlinarith

theorem critical_bad_core_card_budget {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hMax : MaxDegreeLE G (2*k+3)) :
    ((criticalBadCores K k).card:ℝ) ≤ 2*(2*(k:ℝ)+1)*
      (∑ c ∈ K.C, localLoss (2*k+3) k (K.part c).card (degreeIn G K.C c)) := by
  have hl : (∑ c ∈ criticalBadCores K k, localLoss (2*k+3) k (K.part c).card (degreeIn G K.C c)) ≤
      ∑ c ∈ K.C, localLoss (2*k+3) k (K.part c).card (degreeIn G K.C c) := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro c hc _
    exact localLoss_nonneg (2*k+3) k _ _ (card_pos.mpr (K.part_nonempty c hc))
      (K.local_degree_bound _ hMax c hc)
  have hm := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*(2*(k:ℝ)+1))
  have hb : ((criticalBadCores K k).card:ℝ) ≤ 2*(2*(k:ℝ)+1)*
      (∑ c ∈ criticalBadCores K k, localLoss (2*k+3) k (K.part c).card (degreeIn G K.C c)) := by
    calc
      _ = ∑ _c ∈ criticalBadCores K k, (1:ℝ) := by simp
      _ ≤ ∑ c ∈ criticalBadCores K k, 2*(2*(k:ℝ)+1)*
          localLoss (2*k+3) k (K.part c).card (degreeIn G K.C c) :=
        sum_le_sum (fun _ hc => critical_bad_local_margin K k hMax hc)
      _ = _ := by rw [mul_sum]
  exact hb.trans hm

theorem critical_bad_degree_sum {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G (2*k+3)) :
    (∑ c ∈ K.C \ criticalGoodCores K k, degreeIn G K.C c) ≤ 2*k*(criticalBadCores K k).card := by
  have he : (∑ c ∈ K.C \ criticalGoodCores K k, degreeIn G K.C c) =
      ∑ c ∈ criticalBadCores K k, degreeIn G K.C c := by
    symm
    apply sum_subset
    · intro c hc
      obtain ⟨hcC,_,hcg⟩ := mem_filter.mp hc
      exact mem_sdiff.mpr ⟨hcC,hcg⟩
    · intro c hc hcb
      obtain ⟨hcC,hcg⟩ := mem_sdiff.mp hc
      have ha : (K.part c).card = 1 := by
        by_contra hn
        exact hcb (mem_filter.mpr ⟨hcC,hn,hcg⟩)
      exact least_edge_allocation_one_part_isolated K hK hcC ha
  rw [he]
  calc
    _ ≤ ∑ _c ∈ criticalBadCores K k, 2*k :=
      sum_le_sum (fun _ hc => (critical_bad_core_data K k hMax hc).2.2)
    _ = _ := by simp [Nat.mul_comm]

end DirectionA
