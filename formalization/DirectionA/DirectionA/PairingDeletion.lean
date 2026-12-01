import DirectionA.SavingPacking
import DirectionA.OrdinaryDeficitDeletion

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def PairingClosed {G : SimpleGraph V} (M : PerfectPairing G) (X : Finset V) : Prop :=
  ∀ v ∈ X, M.mate v ∈ X

theorem pairing_outside_closed {G : SimpleGraph V} (M : PerfectPairing G) (X : Finset V)
    (hX : PairingClosed M X) {v : V} (hv : v ∉ X) : M.mate v ∉ X := by
  intro hm
  have hh := hX _ hm
  rw [M.involutive v] at hh
  exact hv hh

/-- Restrict the original actual matching after deleting whole matched pairs. -/
def pairing_after_deletion {G : SimpleGraph V} (M : PerfectPairing G) (X : Finset V)
    (hX : PairingClosed M X) : PerfectPairing (G.induce {v | v ∉ X}) where
  mate v := ⟨M.mate v.val,pairing_outside_closed M X hX v.property⟩
  involutive v := Subtype.ext (M.involutive v.val)
  adjacent v := M.adjacent v.val

def liftSavingTriple {X : Finset V} (c : SavingTriple {v // v ∉ X}) : SavingTriple V :=
  (c.1.val,c.2.1.val,c.2.2.val)

theorem savingWitness_after_deletion_lift {G : SimpleGraph V} (M : PerfectPairing G)
    (X : Finset V) (hX : PairingClosed M X) (c : SavingTriple {v // v ∉ X})
    (h : SavingWitness (pairing_after_deletion M X hX) c) :
    SavingWitness M (liftSavingTriple c) := by
  obtain ⟨hxu,hxm,hyu,hym,hux,hmy,hxy⟩ := h
  exact ⟨(fun he => hxu (Subtype.ext he)),(fun he => hxm (Subtype.ext he)),
    (fun he => hyu (Subtype.ext he)),(fun he => hym (Subtype.ext he)),hux,hmy,
    (fun he => hxy (Subtype.ext he))⟩

theorem saving_support_avoids_of_points {G : SimpleGraph V} (M : PerfectPairing G)
    (X : Finset V) (hX : PairingClosed M X) (c : SavingTriple V)
    (hu : c.1 ∉ X) (hx : c.2.1 ∉ X) (hy : c.2.2 ∉ X) :
    Disjoint (savingSupport M c) X := by
  apply disjoint_left.mpr
  intro v hv hvX
  rcases mem_union.mp hv with hv | hv
  · rcases mem_union.mp hv with ht | hs
    · simp only [savingTarget,mem_insert,mem_singleton] at ht
      rcases ht with he | he
      · exact hu (he ▸ hvX)
      · exact pairing_outside_closed M X hX hu (he ▸ hvX)
    · simp only [savingChosen,mem_insert,mem_singleton] at hs
      rcases hs with he | he
      · exact hx (he ▸ hvX)
      · exact hy (he ▸ hvX)
  · obtain ⟨w,hw,he⟩ := mem_image.mp hv
    simp only [savingChosen,mem_insert,mem_singleton] at hw
    rcases hw with hw | hw
    · subst w
      exact pairing_outside_closed M X hX hx (he.symm ▸ hvX)
    · subst w
      exact pairing_outside_closed M X hX hy (he.symm ▸ hvX)

theorem lifted_saving_support_avoids {G : SimpleGraph V} (M : PerfectPairing G)
    (X : Finset V) (hX : PairingClosed M X) (c : SavingTriple {v // v ∉ X}) :
    Disjoint (savingSupport M (liftSavingTriple c)) X :=
  saving_support_avoids_of_points M X hX (liftSavingTriple c) c.1.property
    c.2.1.property c.2.2.property

end DirectionA
