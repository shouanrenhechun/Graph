import DirectionA.MinimumCoreBlockReplacement

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Delete the whole blocks whose assigned external part has more than one
point. The retained vertices are exactly the single-part blocks. -/
noncomputable def ordinaryCoreDeletion {G : SimpleGraph V} (K : Allocation G) : Finset V :=
  univ \ criticalZeroVertices K

/-- Structural output on the actual reachable components of the induced
remainder; the component models contain no domination-number premise. -/
def HalfModelAfterDeletion (G : SimpleGraph V) (X : Finset V) (Δ : ℕ) : Prop :=
  ∀ u : {v // v ∉ X}, HalfComponentModel
    ((G.induce {v | v ∉ X}).induce {z | (G.induce {v | v ∉ X}).Reachable u z}) Δ

theorem ordinary_core_deletion_keep {G : SimpleGraph V} (K : Allocation G) :
    {v | v ∉ ordinaryCoreDeletion K} = (criticalZeroVertices K : Set V) := by
  ext v
  simp [ordinaryCoreDeletion]

theorem ordinary_bad_core_card_bound {G : SimpleGraph V} (K : Allocation G) :
    ((K.C \ criticalZeroCore K).card : ℝ) ≤
      ∑ c ∈ K.C, ((K.part c).card-(1:ℝ)) := by
  calc
    _ = ∑ _c ∈ K.C \ criticalZeroCore K, (1:ℝ) := by simp
    _ ≤ ∑ c ∈ K.C \ criticalZeroCore K, ((K.part c).card-(1:ℝ)) := by
      apply sum_le_sum
      intro c hc
      obtain ⟨hcC,hcZ⟩ := mem_sdiff.mp hc
      have hn : (K.part c).card ≠ 1 := fun he => hcZ (mem_filter.mpr ⟨hcC,he⟩)
      have hp := card_pos.mpr (K.part_nonempty c hcC)
      have htwo : 2 ≤ (K.part c).card := by omega
      have htwoR : (2:ℝ) ≤ (K.part c).card := by exact_mod_cast htwo
      linarith
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg sdiff_subset
      intro c hc _
      have hp : (1:ℝ) ≤ (K.part c).card := by
        exact_mod_cast card_pos.mpr (K.part_nonempty c hc)
      linarith

/-- A degree-independent ordinary-domination stability fee. -/
theorem ordinary_core_deletion_cost {G : SimpleGraph V} (K : Allocation G)
    (hK : IsMinimumDominatingCore G K.C) :
    ((ordinaryCoreDeletion K).card : ℝ) ≤ 6*ordinaryDeficit G := by
  have hb := ordinary_bad_core_card_bound K
  rw [allocation_weight_sum] at hb
  have hdel : (ordinaryCoreDeletion K).card + (criticalZeroVertices K).card =
      Fintype.card V := by
    exact card_sdiff_add_card_eq_card (subset_univ _)
  rw [critical_zero_card] at hdel
  have hsplit : (K.C \ criticalZeroCore K).card + (criticalZeroCore K).card = K.C.card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have hdelR : ((ordinaryCoreDeletion K).card : ℝ) + 2*(criticalZeroCore K).card =
      Fintype.card V := by exact_mod_cast hdel
  have hsplitR : ((K.C \ criticalZeroCore K).card : ℝ) + (criticalZeroCore K).card =
      K.C.card := by exact_mod_cast hsplit
  unfold ordinaryDeficit
  rw [← minimum_core_card_eq_gammaOrd hK]
  nlinarith

theorem ordinary_core_deletion_half {G : SimpleGraph V} (K : Allocation G)
    (hK : IsMinimumDominatingCore G K.C) :
    NoIsolates (G.induce {v | v ∉ ordinaryCoreDeletion K}) ∧
      ∀ D : Finset {v // v ∉ ordinaryCoreDeletion K},
        Dominates (G.induce {v | v ∉ ordinaryCoreDeletion K}) D →
        Fintype.card {v // v ∉ ordinaryCoreDeletion K} ≤ 2*D.card := by
  have hn : NoIsolates (G.induce {v | v ∉ ordinaryCoreDeletion K}) := by
    rw [ordinary_core_deletion_keep]
    exact critical_zero_no_isolates K
  have hl : ∀ D : Finset {v // v ∉ ordinaryCoreDeletion K},
      Dominates (G.induce {v | v ∉ ordinaryCoreDeletion K}) D →
      (criticalZeroCore K).card ≤ D.card := by
    let P : Set V → Prop := fun W => ∀ D : Finset W,
      Dominates (G.induce W) D → (criticalZeroCore K).card ≤ D.card
    change P {v | v ∉ ordinaryCoreDeletion K}
    rw [ordinary_core_deletion_keep]
    exact minimum_core_single_part_replacement K hK
  have hc : Fintype.card {v // v ∉ ordinaryCoreDeletion K} =
      Fintype.card {x // x ∈ (criticalZeroVertices K : Set V)} :=
    @Fintype.card_congr {v // v ∉ ordinaryCoreDeletion K}
      {x // x ∈ (criticalZeroVertices K : Set V)} _ _
      (Set.equivOfEq (ordinary_core_deletion_keep K))
  have hw : Fintype.card {x // x ∈ (criticalZeroVertices K : Set V)} =
      2*(criticalZeroCore K).card := by simpa using critical_zero_card K
  refine ⟨hn,?_⟩
  intro D hD
  have hh := hl D hD
  rw [hc,hw]
  omega

theorem ordinary_core_deletion_models {G : SimpleGraph V} (K : Allocation G)
    (hK : IsMinimumDominatingCore G K.C) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hMax : MaxDegreeLE G Δ) : HalfModelAfterDeletion G (ordinaryCoreDeletion K) Δ := by
  let P : Set V → Prop := fun W => ∀ u : W,
    HalfComponentModel ((G.induce W).induce {z | (G.induce W).Reachable u z}) Δ
  change P {v | v ∉ ordinaryCoreDeletion K}
  rw [ordinary_core_deletion_keep]
  exact ordinary_half_model_classification _ Δ hΔ (critical_zero_no_isolates K)
    (maxDegree_induce _ Δ hMax) (minimum_core_single_part_half_lower K hK)

/-- A real deletion set with an ordinary half-order lower bound, without
any maximum-degree assumption or a pre-existing perfect matching. -/
theorem exists_ordinary_half_deletion (G : SimpleGraph V) (hno : NoIsolates G) :
    ∃ X : Finset V, (X.card : ℝ) ≤ 6*ordinaryDeficit G ∧
      NoIsolates (G.induce {v | v ∉ X}) ∧
      ∀ D : Finset {v // v ∉ X}, Dominates (G.induce {v | v ∉ X}) D →
        Fintype.card {v // v ∉ X} ≤ 2*D.card := by
  obtain ⟨K,hK⟩ := exists_least_edge_allocation G hno
  exact ⟨ordinaryCoreDeletion K,ordinary_core_deletion_cost K hK.1,
    ordinary_core_deletion_half K hK.1⟩

/-- The remaining actual components are single-leaf coronas or C4,
including the inherited base-degree bounds, with fee 6 times the actual deficit. -/
theorem exists_ordinary_model_deletion (G : SimpleGraph V) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G Δ) :
    ∃ X : Finset V, (X.card : ℝ) ≤ 6*ordinaryDeficit G ∧ HalfModelAfterDeletion G X Δ := by
  obtain ⟨K,hK⟩ := exists_least_edge_allocation G hno
  exact ⟨ordinaryCoreDeletion K,ordinary_core_deletion_cost K hK.1,
    ordinary_core_deletion_models K hK.1 Δ hΔ hMax⟩

theorem near_half_ordinary_model_deletion (G : SimpleGraph V) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G Δ) (ε : ℝ)
    (hnear : (1/2-ε)*(Fintype.card V:ℝ) ≤ gammaOrd G) :
    ∃ X : Finset V, (X.card : ℝ) ≤ 6*ε*Fintype.card V ∧ HalfModelAfterDeletion G X Δ := by
  obtain ⟨X,hX,hm⟩ := exists_ordinary_model_deletion G Δ hΔ hno hMax
  refine ⟨X,?_,hm⟩
  unfold ordinaryDeficit at hX
  nlinarith

end DirectionA
