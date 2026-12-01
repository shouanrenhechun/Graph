import DirectionA.OrdinaryDeficitDeletion
import DirectionA.PropertyModelLower

namespace DirectionA
open Finset ForestBipartite DominationTransfer

/-- The actual seven-cycle on residues 0,...,6. -/
def sevenCycle : SimpleGraph (Fin 7) where
  Adj u v := (u.val+1)%7=v.val ∨ (v.val+1)%7=u.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by intro v; fin_cases v <;> decide⟩

instance sevenCycle_decidable : DecidableRel sevenCycle.Adj := by
  intro u v
  change Decidable ((u.val+1)%7=v.val ∨ (v.val+1)%7=u.val)
  infer_instance

theorem sevenCycle_no_isolates : NoIsolates sevenCycle := by
  unfold NoIsolates
  decide

theorem sevenCycle_degree_two : ∀ v, degreeIn sevenCycle univ v = 2 := by
  classical
  have hu : (univ:Finset (Fin 7)) = {0,1,2,3,4,5,6} := by decide
  intro v
  fin_cases v <;> norm_num [degreeIn,neighbors,hu,sevenCycle,Finset.filter_insert,Finset.filter_singleton]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem sevenCycle_dominating_card_lower :
    ∀ D : Finset (Fin 7), Dominates sevenCycle D → 3 ≤ D.card := by
  unfold Dominates
  decide

theorem sevenCycle_dominating_three :
    Dominates sevenCycle ({0,2,4} : Finset (Fin 7)) ∧
      ({0,2,4} : Finset (Fin 7)).card=3 := by
  unfold Dominates
  decide

/- Finite kernel verification on every deletion of at most two vertices:
if no isolate remains, an actual dominating set beats half the order. -/
set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem sevenCycle_small_deletion_certificate :
    ∀ X : Finset (Fin 7), X.card ≤ 2 →
      NoIsolates (sevenCycle.induce {v | v ∉ X}) →
      ∃ D : Finset {v : Fin 7 // v ∉ X},
        Dominates (sevenCycle.induce {v | v ∉ X}) D ∧
        2*D.card < Fintype.card {v : Fin 7 // v ∉ X} := by
  unfold NoIsolates Dominates
  decide

/- Removing three consecutive vertices leaves the actual four-vertex path. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem sevenCycle_three_deletion_certificate :
    let X : Finset (Fin 7) := {0,1,2}
    X.card=3 ∧ NoIsolates (sevenCycle.induce {v | v ∉ X}) ∧
      ∀ D : Finset {v : Fin 7 // v ∉ X},
        Dominates (sevenCycle.induce {v | v ∉ X}) D →
        Fintype.card {v : Fin 7 // v ∉ X} ≤ 2*D.card := by
  dsimp
  unfold NoIsolates Dominates
  decide

end DirectionA
