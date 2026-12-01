import DirectionA.CriticalHalfClassification

namespace DirectionA
open Finset ForestBipartite DominationTransfer

abbrev SixVertex := Bool × Option Bool
abbrev SixMatrix := Bool → Bool → Bool

def sixAdj (r : SixMatrix) : SixVertex → SixVertex → Prop
  | (s,none),(t,none) => s ≠ t
  | (s,none),(t,some _) => s = t
  | (s,some _),(t,none) => s = t
  | (s,some i),(t,some j) => s ≠ t ∧ (if s then r j i else r i j) = true

def sixGraph (r : SixMatrix) : SimpleGraph SixVertex where
  Adj := sixAdj r
  symm := ⟨by
    rintro ⟨s,a⟩ ⟨t,b⟩ h
    cases a <;> cases b <;> cases s <;> cases t <;> simpa [sixAdj] using h⟩
  loopless := ⟨by rintro ⟨s,a⟩; cases a <;> simp [sixAdj]⟩

instance sixGraph_decidable (r : SixMatrix) : DecidableRel (sixGraph r).Adj := by
  rintro ⟨s,a⟩ ⟨t,b⟩
  cases a <;> cases b <;> dsimp [sixGraph,sixAdj] <;> infer_instance

def sixCanonicalMatrix (t : Fin 4) (i j : Bool) : Bool :=
  if t.val = 0 then false else if t.val = 1 then !i && !j else if t.val = 2 then !i else true

def sixException (t : Fin 4) : SimpleGraph SixVertex := sixGraph (sixCanonicalMatrix t)

instance sixException_decidable (t : Fin 4) : DecidableRel (sixException t).Adj :=
  sixGraph_decidable (sixCanonicalMatrix t)

def sixRelabel (s a b : Bool) (v : SixVertex) : SixVertex :=
  (Bool.xor v.1 s,v.2.map fun j => Bool.xor j (if v.1 then b else a))

theorem sixRelabel_bijective (s a b : Bool) : Function.Bijective (sixRelabel s a b) := by
  have h : Function.LeftInverse (sixRelabel s (if s then b else a) (if s then a else b))
      (sixRelabel s a b) := by
    rintro ⟨i,j⟩
    cases s <;> cases a <;> cases b <;> cases i <;> cases j with
    | none => rfl
    | some j => cases j <;> rfl
  have h' : Function.RightInverse (sixRelabel s (if s then b else a) (if s then a else b))
      (sixRelabel s a b) := by
    rintro ⟨i,j⟩
    cases s <;> cases a <;> cases b <;> cases i <;> cases j with
    | none => rfl
    | some j => cases j <;> rfl
  exact ⟨h.injective,h'.surjective⟩

def SixIndependentDom (r : SixMatrix) (D : Finset SixVertex) : Prop :=
  Dominates (sixGraph r) D ∧ ∀ x ∈ D, ∀ y ∈ D, ¬ (sixGraph r).Adj x y

instance sixIndependentDom_decidable (r : SixMatrix) (D : Finset SixVertex) :
    Decidable (SixIndependentDom r D) := by
  unfold SixIndependentDom Dominates
  infer_instance

def SmallSixDom (r : SixMatrix) : Prop :=
  ∃ D ∈ (univ : Finset SixVertex).powerset, D.card ≤ 2 ∧ SixIndependentDom r D

instance smallSixDom_decidable (r : SixMatrix) : Decidable (SmallSixDom r) := by
  unfold SmallSixDom
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem six_matrix_dichotomy : ∀ r : SixMatrix, SmallSixDom r ∨
    ∃ t : Fin 4, ∃ s a b : Bool, ∀ v w : SixVertex,
      (sixGraph r).Adj v w ↔ (sixException t).Adj (sixRelabel s a b v) (sixRelabel s a b w) := by
  decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem six_canonical_lower_finite : ∀ t : Fin 4, ∀ D ∈ (univ : Finset SixVertex).powerset,
    SixIndependentDom (sixCanonicalMatrix t) D → 3 ≤ D.card := by
  decide

set_option maxRecDepth 10000 in
theorem six_three_witness : ∀ r : SixMatrix, SixIndependentDom r
    ({(false,none),(true,some false),(true,some true)} : Finset SixVertex) := by
  decide

theorem six_exception_gamma (t : Fin 4) : gammaK (sixException t) 0 = 3 := by
  classical
  let D : Finset SixVertex := {(false,none),(true,some false),(true,some true)}
  have hd := six_three_witness (sixCanonicalMatrix t)
  have hdeg : DegenerateOn (sixException t) 0 D :=
    (degenerate_zero_iff_independent _ D).mpr hd.2
  have hu := gamma_le _ (DegenerateOn (sixException t) 0) (exists_degenerate_dominating _ 0) hd.1 hdeg
  have hc : D.card = 3 := by decide
  obtain ⟨T,hT,hTdeg,hTc⟩ := gamma_spec _ (DegenerateOn (sixException t) 0) (exists_degenerate_dominating _ 0)
  have hl := six_canonical_lower_finite t T (mem_powerset.mpr (subset_univ _))
    ⟨hT,(degenerate_zero_iff_independent _ T).mp hTdeg⟩
  change gammaK (sixException t) 0 ≤ D.card at hu
  change T.card = gammaK (sixException t) 0 at hTc
  omega

end DirectionA
