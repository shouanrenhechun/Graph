import DirectionA.NearHalfOrdinarySharpness
import DirectionA.OrdinaryDeletionAdditivity
import DirectionA.DegenerateDisjointSum

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical

/-- The path 0--1--2, used in the half-range construction of A6. -/
def pathThree : SimpleGraph (Fin 3) where
  Adj u v := (u=1 ∧ v≠1) ∨ (v=1 ∧ u≠1)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro v; simp⟩

instance pathThree_decidable : DecidableRel pathThree.Adj := by
  intro u v
  change Decidable ((u=1 ∧ v≠1) ∨ (v=1 ∧ u≠1))
  infer_instance

theorem pathThree_no_isolates : NoIsolates pathThree := by
  unfold NoIsolates
  decide

theorem pathThree_maxDegree : MaxDegreeLE pathThree 2 := by
  have hu : (univ : Finset (Fin 3)) = {0,1,2} := by decide
  intro v
  fin_cases v <;> norm_num [degreeIn,neighbors,hu,pathThree,Finset.filter_insert,Finset.filter_singleton]

theorem pathThree_dominating_one : Dominates pathThree ({1} : Finset (Fin 3)) := by
  unfold Dominates
  decide

theorem pathThree_gammaOrd : gammaOrd pathThree = 1 := by
  have hu := gamma_le pathThree (fun _ => True) (exists_ordinary_dominating _)
    pathThree_dominating_one trivial
  obtain ⟨D,hD,_,hc⟩ := gamma_spec pathThree (fun _ => True) (exists_ordinary_dominating _)
  have hl : 1 ≤ D.card := by
    by_contra hn
    have he : D=∅ := card_eq_zero.mp (by omega)
    obtain ⟨v,hv,_⟩ := hD 0 (by simp [he])
    simpa [he] using hv
  change gammaOrd pathThree ≤ ({1} : Finset (Fin 3)).card at hu
  change D.card=gammaOrd pathThree at hc
  simp only [card_singleton] at hu
  omega

theorem pathThree_gammaK (k : ℕ) : gammaK pathThree k = 1 := by
  have hd : DegenerateOn pathThree k ({1} : Finset (Fin 3)) := by
    intro T hT hne
    have he : T={1} := (hne.subset_singleton_iff).mp hT
    subst T
    exact ⟨1,by simp,by simp [degreeIn,neighbors,pathThree,Finset.filter_singleton]⟩
  have hu := gamma_le pathThree (DegenerateOn pathThree k) (exists_degenerate_dominating _ k)
    pathThree_dominating_one hd
  obtain ⟨D,hD,_,hc⟩ := gamma_spec pathThree (DegenerateOn pathThree k)
    (exists_degenerate_dominating _ k)
  have hl := gamma_le pathThree (fun _ => True) (exists_ordinary_dominating _ ) hD trivial
  change gammaOrd pathThree ≤ D.card at hl
  rw [pathThree_gammaOrd] at hl
  change gammaK pathThree k ≤ ({1} : Finset (Fin 3)).card at hu
  change D.card=gammaK pathThree k at hc
  simp only [card_singleton] at hu
  omega

/-- Deleting an endpoint leaves an actual K2; the target includes no isolates. -/
theorem pathThree_endpoint_repair : OrdinaryHalfAfterDeletion pathThree ({0} : Finset (Fin 3)) := by
  unfold OrdinaryHalfAfterDeletion NoIsolates Dominates
  decide

theorem pathThree_half_deletion_lower (X : Finset (Fin 3))
    (h : OrdinaryHalfAfterDeletion pathThree X) : 1 ≤ X.card := by
  by_contra hn
  have he : X=∅ := card_eq_zero.mp (by omega)
  subst X
  let D : Finset {v : Fin 3 // v ∉ (∅ : Finset (Fin 3))} := {⟨1,by simp⟩}
  have hd : Dominates (pathThree.induce {v | v ∉ (∅ : Finset (Fin 3))}) D := by
    unfold Dominates D
    decide
  have hb := h.2 D hd
  norm_num [D] at hb

theorem pathThree_deletionDistance : ordinaryHalfDeletionDistance pathThree = 1 := by
  have hu := ordinaryHalfDeletionDistance_le pathThree {0} pathThree_endpoint_repair
  obtain ⟨X,hX,hc⟩ := ordinaryHalfDeletionDistance_spec pathThree
  have hl := pathThree_half_deletion_lower X hX
  simp only [card_singleton] at hu
  omega

theorem matchingPadding_gammaK (N k : ℕ) : gammaK (matchingPadding N) k = N := by
  simpa only [matchingPadding,Fintype.card_fin] using
    leafCorona_gamma (⊥ : SimpleGraph (Fin N)) k

theorem matchingPadding_deletionDistance (N : ℕ) :
    ordinaryHalfDeletionDistance (matchingPadding N) = 0 := by
  have hu := ordinaryHalfDeletionDistance_le_six (matchingPadding N) (matchingPadding_no_isolates N)
  have hz : ordinaryDeficit (matchingPadding N) = 0 := by
    simp [ordinaryDeficit, matchingPadding_gammaOrd]
  rw [hz] at hu
  have hn : (ordinaryHalfDeletionDistance (matchingPadding N):ℝ) ≤ 0 := by linarith
  exact_mod_cast le_antisymm hn (Nat.cast_nonneg _)

/-- On degree-at-most-two graphs, the actual k-half equality target is
equivalent to the ordinary structural target, for every k. -/
theorem degree_two_half_equality_after_deletion_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hMax : MaxDegreeLE G 2) (X : Finset V) (k : ℕ) :
    (NoIsolates (G.induce {v | v ∉ X}) ∧
      (gammaK (G.induce {v | v ∉ X}) k : ℝ) =
        (Fintype.card {v // v ∉ X} : ℝ)/2) ↔ OrdinaryHalfAfterDeletion G X := by
  let R := G.induce {v | v ∉ X}
  have hm : MaxDegreeLE R 2 := maxDegree_induce _ 2 hMax
  constructor
  · rintro ⟨hn,he⟩
    have ht := (half_noncritical_equality_iff_components R 2 k (by omega) hn hm (by omega)).mp he
    exact halfModelAfterDeletion_ordinary_half G X 2 ht
  · intro h
    have ht := (ordinaryHalfAfterDeletion_iff_models G X 2 (by omega) hMax).mp h
    exact ⟨h.1,(half_noncritical_equality_iff_components R 2 k (by omega) h.1 hm (by omega)).mpr ht⟩

end DirectionA
