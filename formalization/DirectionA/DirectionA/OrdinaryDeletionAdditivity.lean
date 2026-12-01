import DirectionA.OrdinaryDisjointSum

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem ordinaryHalfAfterDeletion_disjoint_sum_right (G : SimpleGraph V) (H : SimpleGraph W)
    (X : Finset (V ⊕ W)) (h : OrdinaryHalfAfterDeletion (G ⊕g H) X) :
    OrdinaryHalfAfterDeletion H X.toRight := by
  obtain ⟨hn,hh⟩ := ordinary_half_of_iso (disjointSumDeletionIso G H X) h.1 h.2
  let A := G.induce {v | v ∉ X.toLeft}
  let B := H.induce {w | w ∉ X.toRight}
  let e : (B ⊕g A) ≃g (A ⊕g B) := SimpleGraph.Iso.sumComm
  obtain ⟨hn',hh'⟩ := ordinary_half_of_iso e hn hh
  exact ordinary_half_disjoint_sum_left B A hn' hh'

theorem ordinary_half_disjoint_sum (G : SimpleGraph V) (H : SimpleGraph W)
    (hnG : NoIsolates G) (hnH : NoIsolates H)
    (hhG : ∀ D : Finset V, Dominates G D → Fintype.card V ≤ 2*D.card)
    (hhH : ∀ D : Finset W, Dominates H D → Fintype.card W ≤ 2*D.card) :
    NoIsolates (G ⊕g H) ∧ ∀ D : Finset (V ⊕ W), Dominates (G ⊕g H) D →
      Fintype.card (V ⊕ W) ≤ 2*D.card := by
  refine ⟨noIsolates_disjoint_sum G H hnG hnH,?_⟩
  intro D hD
  have hl := hhG D.toLeft (dominates_disjoint_sum_left hD)
  have hr := hhH D.toRight (dominates_disjoint_sum_right hD)
  have hc := card_toLeft_add_card_toRight (u := D)
  rw [Fintype.card_sum]
  omega

/-- Actual ordinary half-order repair is equivalent to actual repair on
both original summands. No target inheritance premise is assumed. -/
theorem ordinaryHalfAfterDeletion_disjoint_sum_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (X : Finset (V ⊕ W)) : OrdinaryHalfAfterDeletion (G ⊕g H) X ↔
      OrdinaryHalfAfterDeletion G X.toLeft ∧ OrdinaryHalfAfterDeletion H X.toRight := by
  constructor
  · intro h
    exact ⟨ordinaryHalfAfterDeletion_disjoint_sum_left G H X h,
      ordinaryHalfAfterDeletion_disjoint_sum_right G H X h⟩
  · rintro ⟨hG,hH⟩
    obtain ⟨hn,hh⟩ := ordinary_half_disjoint_sum _ _ hG.1 hH.1 hG.2 hH.2
    exact ordinary_half_of_iso (disjointSumDeletionIso G H X).symm hn hh

theorem exists_ordinary_half_deletion_card (G : SimpleGraph V) :
    ∃ n : ℕ, ∃ X : Finset V, OrdinaryHalfAfterDeletion G X ∧ X.card=n := by
  letI : IsEmpty {v : V // v ∉ (univ:Finset V)} :=
    ⟨fun v => v.property (mem_univ _)⟩
  refine ⟨Fintype.card V,univ,⟨?_,?_⟩,card_univ⟩
  · intro v
    exact (v.property (mem_univ _)).elim
  · intro D _
    simp

/-- Actual minimum vertex-deletion distance to the no-isolates ordinary
half-order class. Feasibility is proved even for graphs with isolates. -/
noncomputable def ordinaryHalfDeletionDistance (G : SimpleGraph V) : ℕ :=
  Nat.find (exists_ordinary_half_deletion_card G)

theorem ordinaryHalfDeletionDistance_spec (G : SimpleGraph V) :
    ∃ X : Finset V, OrdinaryHalfAfterDeletion G X ∧ X.card=ordinaryHalfDeletionDistance G :=
  Nat.find_spec (exists_ordinary_half_deletion_card G)

theorem ordinaryHalfDeletionDistance_le (G : SimpleGraph V) (X : Finset V)
    (h : OrdinaryHalfAfterDeletion G X) : ordinaryHalfDeletionDistance G ≤ X.card :=
  Nat.find_min' (exists_ordinary_half_deletion_card G) ⟨X,h,rfl⟩

/-- Exact deletion-distance additivity over actual disjoint sums. -/
theorem ordinaryHalfDeletionDistance_disjoint_sum (G : SimpleGraph V) (H : SimpleGraph W) :
    ordinaryHalfDeletionDistance (G ⊕g H) =
      ordinaryHalfDeletionDistance G + ordinaryHalfDeletionDistance H := by
  apply le_antisymm
  · obtain ⟨A,hA,hcA⟩ := ordinaryHalfDeletionDistance_spec G
    obtain ⟨B,hB,hcB⟩ := ordinaryHalfDeletionDistance_spec H
    have ht : OrdinaryHalfAfterDeletion (G ⊕g H) (A.disjSum B) :=
      (ordinaryHalfAfterDeletion_disjoint_sum_iff G H _).mpr (by simpa using And.intro hA hB)
    have hc := ordinaryHalfDeletionDistance_le (G ⊕g H) _ ht
    rw [card_disjSum,hcA,hcB] at hc
    exact hc
  · obtain ⟨X,hX,hc⟩ := ordinaryHalfDeletionDistance_spec (G ⊕g H)
    obtain ⟨hl,hr⟩ := (ordinaryHalfAfterDeletion_disjoint_sum_iff G H X).mp hX
    have hL := ordinaryHalfDeletionDistance_le G X.toLeft hl
    have hR := ordinaryHalfDeletionDistance_le H X.toRight hr
    have hs := card_toLeft_add_card_toRight (u := X)
    omega

theorem ordinaryHalfDeletionDistance_le_six (G : SimpleGraph V) (hno : NoIsolates G) :
    (ordinaryHalfDeletionDistance G:ℝ) ≤ 6*ordinaryDeficit G := by
  obtain ⟨X,hX,ht⟩ := exists_ordinary_half_deletion G hno
  have hl : (ordinaryHalfDeletionDistance G:ℝ) ≤ X.card := by
    exact_mod_cast ordinaryHalfDeletionDistance_le G X ht
  exact hl.trans hX

theorem ordinaryHalfAfterDeletion_iff_models (G : SimpleGraph V) (X : Finset V) (Δ : ℕ)
    (hΔ : 1≤Δ) (hMax : MaxDegreeLE G Δ) :
    OrdinaryHalfAfterDeletion G X ↔ HalfModelAfterDeletion G X Δ := by
  constructor
  · intro h
    let T := {v : V // v ∉ X}
    let i : Fintype T := inferInstance
    have hm := @maxDegree_induce V _ _ G {v | v ∉ X} i Δ hMax
    exact @ordinary_half_model_classification T i _ (G.induce {v | v ∉ X}) Δ hΔ h.1 hm h.2
  · exact halfModelAfterDeletion_ordinary_half G X Δ

/-- The numeric repair distance is also the exact minimum for the actual
remaining-component model target, with its inherited degree bound. -/
theorem ordinaryHalfDeletionDistance_model_spec (G : SimpleGraph V) (Δ : ℕ)
    (hΔ : 1≤Δ) (hMax : MaxDegreeLE G Δ) :
    ∃ X : Finset V, HalfModelAfterDeletion G X Δ ∧ X.card=ordinaryHalfDeletionDistance G ∧
      ∀ Y : Finset V, HalfModelAfterDeletion G Y Δ → ordinaryHalfDeletionDistance G ≤ Y.card := by
  obtain ⟨X,hX,hc⟩ := ordinaryHalfDeletionDistance_spec G
  refine ⟨X,(ordinaryHalfAfterDeletion_iff_models G X Δ hΔ hMax).mp hX,hc,?_⟩
  intro Y hY
  exact ordinaryHalfDeletionDistance_le G Y (halfModelAfterDeletion_ordinary_half G Y Δ hY)

end DirectionA
