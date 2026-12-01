import DirectionA.PairingSquareComponent
import DirectionA.SingleLeaf

namespace DirectionA
open Finset ForestBipartite DominationTransfer
variable {V : Type*} [Fintype V] [DecidableEq V]

def PairingLeaf {G : SimpleGraph V} (M : PerfectPairing G) (v : V) : Prop :=
  ∀ z, G.Adj v z → z = M.mate v

theorem leaf_pairing_core_exists {G : SimpleGraph V} (M : PerfectPairing G)
    (hpair : ∀ v, PairingLeaf M v ∨ PairingLeaf M (M.mate v)) :
    ∃ C : Finset V, (∀ v, v ∈ C ↔ M.mate v ∉ C) ∧
      ∀ c ∈ C, ∀ z, G.Adj (M.mate c) z → z = c := by
  classical
  let rank : V → Fin (Fintype.card V) := Fintype.equivFin V
  let C := univ.filter fun v => ¬ PairingLeaf M v ∨
    (PairingLeaf M (M.mate v) ∧ rank v < rank (M.mate v))
  have hm (v : V) : v ∈ C ↔ ¬ PairingLeaf M v ∨
      (PairingLeaf M (M.mate v) ∧ rank v < rank (M.mate v)) := by simp [C]
  refine ⟨C, ?_, ?_⟩
  · intro v
    rw [hm v, hm (M.mate v), M.involutive v]
    have hne : rank v ≠ rank (M.mate v) := fun he =>
      pairing_no_fixed M v ((Fintype.equivFin V).injective he).symm
    have hp := hpair v
    by_cases hv : PairingLeaf M v <;> by_cases hh : PairingLeaf M (M.mate v) <;>
      simp_all only [not_true_eq_false, not_false_eq_true, false_or, true_or,
        true_and, false_and, not_lt]
    omega
  · intro c hc z hz
    have hp : PairingLeaf M (M.mate c) := by
      rcases (hm c).mp hc with hn | hh
      · exact (hpair c).resolve_left hn
      · exact hh.1
    simpa only [M.involutive c] using hp z hz

theorem leaf_pairing_core_iso {G : SimpleGraph V} (M : PerfectPairing G)
    (C : Finset V) (hone : ∀ v, v ∈ C ↔ M.mate v ∉ C)
    (hleaf : ∀ c ∈ C, ∀ z, G.Adj (M.mate c) z → z = c) :
    Nonempty (leafCorona (G.induce (C : Set V)) ≃g G) := by
  classical
  let f : C × Bool → V := fun p => if p.2 then M.mate p.1.val else p.1.val
  have hn (c : C) : M.mate c.val ∉ C := (hone c.val).mp c.property
  have hi : Function.Injective f := by
    rintro ⟨c,b⟩ ⟨d,e⟩ he
    cases b <;> cases e
    · exact Prod.ext (Subtype.ext he) rfl
    · change c.val = M.mate d.val at he
      exact (hn d (he ▸ c.property)).elim
    · change M.mate c.val = d.val at he
      exact (hn c (he.symm ▸ d.property)).elim
    · change M.mate c.val = M.mate d.val at he
      exact Prod.ext (Subtype.ext (M.involutive.injective he)) rfl
  have hs : Function.Surjective f := by
    intro v
    by_cases hv : v ∈ C
    · exact ⟨(⟨v,hv⟩,false), rfl⟩
    · have hm : M.mate v ∈ C := (hone (M.mate v)).mpr (by simpa only [M.involutive v] using hv)
      exact ⟨(⟨M.mate v,hm⟩,true), M.involutive v⟩
  refine ⟨{toEquiv := Equiv.ofBijective f ⟨hi,hs⟩, map_rel_iff' := ?_}⟩
  rintro ⟨c,b⟩ ⟨d,e⟩
  cases b <;> cases e
  · rfl
  · change G.Adj c.val (M.mate d.val) ↔ c = d
    constructor
    · exact fun h => Subtype.ext (hleaf d.val d.property c.val h.symm)
    · intro h; subst d; exact M.adjacent c.val
  · change G.Adj (M.mate c.val) d.val ↔ c = d
    constructor
    · exact fun h => Subtype.ext (hleaf c.val c.property d.val h).symm
    · intro h; subst d; exact (M.adjacent c.val).symm
  · change G.Adj (M.mate c.val) (M.mate d.val) ↔ False
    refine iff_false_intro ?_
    intro h
    have he := hleaf c.val c.property (M.mate d.val) h
    exact hn d (he.symm ▸ c.property)

theorem leaf_pairing_corona_iso {G : SimpleGraph V} (M : PerfectPairing G)
    (hpair : ∀ v, PairingLeaf M v ∨ PairingLeaf M (M.mate v)) :
    ∃ C : Finset V, Nonempty (leafCorona (G.induce (C : Set V)) ≃g G) := by
  obtain ⟨C, hone, hleaf⟩ := leaf_pairing_core_exists M hpair
  exact ⟨C, leaf_pairing_core_iso M C hone hleaf⟩

end DirectionA
