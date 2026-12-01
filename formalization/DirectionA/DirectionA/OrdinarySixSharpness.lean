import DirectionA.SevenCycleCertificates

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Actual ordinary half-order target, including the no-isolates condition. -/
def OrdinaryHalfAfterDeletion (G : SimpleGraph V) (X : Finset V) : Prop :=
  NoIsolates (G.induce {v | v ∉ X}) ∧
    ∀ D : Finset {v // v ∉ X}, Dominates (G.induce {v | v ∉ X}) D →
      Fintype.card {v // v ∉ X} ≤ 2*D.card

theorem halfComponentModel_no_isolates {G : SimpleGraph V} (Δ : ℕ)
    (h : HalfComponentModel G Δ) : NoIsolates G := by
  rcases h with ⟨_,⟨e⟩⟩ | ⟨m,H,_,⟨e⟩⟩
  · intro v
    obtain ⟨w,hw⟩ := square_degree_and_no_isolates.2 (e.symm v)
    exact ⟨e w,by simpa only [e.apply_symm_apply] using e.map_rel_iff.mpr hw⟩
  · have hn : NoIsolates (leafCorona H) := by
      rintro ⟨w,b⟩
      refine ⟨(w,!b),?_⟩
      cases b <;> rfl
    intro v
    obtain ⟨w,hw⟩ := hn (e.symm v)
    exact ⟨e w,by simpa only [e.apply_symm_apply] using e.map_rel_iff.mpr hw⟩

/-- The genuine component-model target implies the ordinary numeric target. -/
theorem halfModelAfterDeletion_ordinary_half (G : SimpleGraph V) (X : Finset V) (Δ : ℕ)
    (h : HalfModelAfterDeletion G X Δ) : OrdinaryHalfAfterDeletion G X := by
  let R := G.induce {v | v ∉ X}
  letI : Fintype R.ConnectedComponent := Fintype.ofFinite _
  letI (c : R.ConnectedComponent) : Fintype c := Fintype.ofFinite _
  constructor
  · intro u
    obtain ⟨w,hw⟩ := halfComponentModel_no_isolates Δ (h u) ⟨u,SimpleGraph.Reachable.refl _⟩
    exact ⟨w.val,hw⟩
  · intro D hD
    change Fintype.card {v // v ∉ X} ≤ 2*D.card
    calc
      Fintype.card {v // v ∉ X} = ∑ c : R.ConnectedComponent, Fintype.card c :=
        (sum_component_card R).symm
      _ ≤ ∑ c : R.ConnectedComponent, 2*(componentSelection R c D).card := by
        apply sum_le_sum
        intro c _
        obtain ⟨u,hu⟩ := c.nonempty_supp
        exact halfComponentModel_dominating_lower Δ
          (halfComponentModel_iso (component_root_iso c u hu) Δ (h u))
          (dominates_componentSelection R c hD)
      _ = 2*D.card := by rw [← mul_sum,sum_componentSelection_card]

theorem sevenCycle_gammaOrd : gammaOrd sevenCycle = 3 := by
  obtain ⟨D,hD,_,hc⟩ := gamma_spec sevenCycle (fun _ => True) (exists_ordinary_dominating sevenCycle)
  have hl := sevenCycle_dominating_card_lower D hD
  change D.card = gammaOrd sevenCycle at hc
  have hu := gamma_le sevenCycle (fun _ => True) (exists_ordinary_dominating sevenCycle)
    sevenCycle_dominating_three.1 trivial
  change gammaOrd sevenCycle ≤ ({0,2,4}:Finset (Fin 7)).card at hu
  rw [sevenCycle_dominating_three.2] at hu
  omega

theorem sevenCycle_ordinaryDeficit : ordinaryDeficit sevenCycle = 1/2 := by
  norm_num [ordinaryDeficit,sevenCycle_gammaOrd]

theorem sevenCycle_half_deletion_card_lower (X : Finset (Fin 7))
    (h : OrdinaryHalfAfterDeletion sevenCycle X) : 3 ≤ X.card := by
  by_contra hn
  obtain ⟨D,hD,hsmall⟩ := sevenCycle_small_deletion_certificate X (by omega) h.1
  have hl := h.2 D hD
  omega

theorem sevenCycle_minimum_half_deletion :
    ∃ X : Finset (Fin 7), X.card=3 ∧ OrdinaryHalfAfterDeletion sevenCycle X ∧
      ∀ Y : Finset (Fin 7), OrdinaryHalfAfterDeletion sevenCycle Y → X.card ≤ Y.card := by
  let X : Finset (Fin 7) := {0,1,2}
  have hc := sevenCycle_three_deletion_certificate
  refine ⟨X,hc.1,hc.2,?_⟩
  intro Y hY
  rw [hc.1]
  exact sevenCycle_half_deletion_card_lower Y hY

theorem sevenCycle_model_deletion_card_lower (X : Finset (Fin 7)) (Δ : ℕ)
    (h : HalfModelAfterDeletion sevenCycle X Δ) : 3 ≤ X.card :=
  sevenCycle_half_deletion_card_lower X (halfModelAfterDeletion_ordinary_half sevenCycle X Δ h)

theorem sevenCycle_minimum_model_deletion :
    ∃ X : Finset (Fin 7), X.card=3 ∧ HalfModelAfterDeletion sevenCycle X 2 ∧
      ∀ Y : Finset (Fin 7), HalfModelAfterDeletion sevenCycle Y 2 → X.card ≤ Y.card := by
  have hm : MaxDegreeLE sevenCycle 2 := fun v => (sevenCycle_degree_two v).le
  obtain ⟨X,hX,hmodel⟩ := exists_ordinary_model_deletion sevenCycle 2 (by omega) sevenCycle_no_isolates hm
  rw [sevenCycle_ordinaryDeficit] at hX
  have hl := sevenCycle_model_deletion_card_lower X 2 hmodel
  have hr : (X.card:ℝ) ≤ 3 := by linarith
  have hn : X.card ≤ 3 := by exact_mod_cast hr
  refine ⟨X,by omega,hmodel,?_⟩
  intro Y hY
  exact hn.trans (sevenCycle_model_deletion_card_lower Y 2 hY)

/-- A coefficient valid for actual ordinary half-order deletions on every
finite graph without isolates. -/
def IsOrdinaryHalfDeletionCoefficient (c : ℝ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W), NoIsolates G →
    ∃ X : Finset W, (X.card:ℝ) ≤ c*ordinaryDeficit G ∧ OrdinaryHalfAfterDeletion G X

theorem ordinary_half_deletion_coefficient_iff (c : ℝ) :
    IsOrdinaryHalfDeletionCoefficient c ↔ 6 ≤ c := by
  constructor
  · intro hc
    obtain ⟨X,hX,ht⟩ := hc (Fin 7) sevenCycle sevenCycle_no_isolates
    have hn : (3:ℝ) ≤ X.card := by exact_mod_cast sevenCycle_half_deletion_card_lower X ht
    rw [sevenCycle_ordinaryDeficit] at hX
    linarith
  · intro hc W _ _ G hno
    obtain ⟨X,hX,ht⟩ := exists_ordinary_half_deletion G hno
    exact ⟨X,hX.trans (mul_le_mul_of_nonneg_right hc (ordinaryDeficit_nonneg G hno)),ht⟩

/-- The same optimal coefficient for the actual single-leaf-corona/C4
remaining-component model target, with inherited degree bounds. -/
def IsOrdinaryModelDeletionCoefficient (c : ℝ) : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) (Δ : ℕ),
    1 ≤ Δ → NoIsolates G → MaxDegreeLE G Δ →
    ∃ X : Finset W, (X.card:ℝ) ≤ c*ordinaryDeficit G ∧ HalfModelAfterDeletion G X Δ

theorem ordinary_model_deletion_coefficient_iff (c : ℝ) :
    IsOrdinaryModelDeletionCoefficient c ↔ 6 ≤ c := by
  constructor
  · intro hc
    have hm : MaxDegreeLE sevenCycle 2 := fun v => (sevenCycle_degree_two v).le
    obtain ⟨X,hX,ht⟩ := hc (Fin 7) sevenCycle 2 (by omega) sevenCycle_no_isolates hm
    have hn : (3:ℝ) ≤ X.card := by exact_mod_cast sevenCycle_model_deletion_card_lower X 2 ht
    rw [sevenCycle_ordinaryDeficit] at hX
    linarith
  · intro hc W _ _ G Δ hΔ hno hMax
    obtain ⟨X,hX,ht⟩ := exists_ordinary_model_deletion G Δ hΔ hno hMax
    exact ⟨X,hX.trans (mul_le_mul_of_nonneg_right hc (ordinaryDeficit_nonneg G hno)),ht⟩

end DirectionA
