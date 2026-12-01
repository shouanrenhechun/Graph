import DirectionA.PairingSquare

namespace DirectionA
open Finset ForestBipartite DominationTransfer
variable {V : Type*} [Fintype V] [DecidableEq V]

def squareGraph : SimpleGraph (Bool × Bool) where
  Adj a b := (a.1 ≠ b.1 ∧ a.2 = b.2) ∨ (a.1 = b.1 ∧ a.2 ≠ b.2)
  symm := ⟨by intro a b h; simpa [ne_comm, eq_comm] using h⟩
  loopless := ⟨by intro a; simp⟩

def squareVertex {G : SimpleGraph V} (M : PerfectPairing G) (u x : V) : Bool × Bool → V
  | (false, false) => u
  | (false, true) => M.mate u
  | (true, false) => x
  | (true, true) => M.mate x

theorem pairingSquare_reachable_iff {G : SimpleGraph V} (M : PerfectPairing G)
    {u x : V} (hs : IsPairingSquare M u x) (z : V) :
    G.Reachable u z ↔ z = u ∨ z = M.mate u ∨ z = x ∨ z = M.mate x := by
  obtain ⟨hxu, hxv, h0, h1, h2, h3⟩ := hs
  have hux : G.Adj u x := (h0 x).mpr (Or.inr rfl)
  have hclosed : ∀ a, (a = u ∨ a = M.mate u ∨ a = x ∨ a = M.mate x) →
      ∀ b, G.Adj a b → (b = u ∨ b = M.mate u ∨ b = x ∨ b = M.mate x) := by
    intro a ha b hab
    rcases ha with rfl | rfl | rfl | rfl
    · exact ((h0 b).mp hab).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h)))
    · exact ((h1 b).mp hab).elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h)))
    · exact ((h2 b).mp hab).elim (fun h => Or.inr (Or.inr (Or.inr h))) Or.inl
    · exact ((h3 b).mp hab).elim (fun h => Or.inr (Or.inr (Or.inl h))) (fun h => Or.inr (Or.inl h))
  constructor
  · rintro ⟨p⟩
    have hw : ∀ {a b : V}, G.Walk a b →
        (a = u ∨ a = M.mate u ∨ a = x ∨ a = M.mate x) →
        (b = u ∨ b = M.mate u ∨ b = x ∨ b = M.mate x) := by
      intro a b q
      induction q with
      | nil => exact id
      | cons h q ih => exact fun ha => ih (hclosed _ ha _ h)
    exact hw p (Or.inl rfl)
  · rintro (rfl | rfl | rfl | rfl)
    · exact SimpleGraph.Reachable.refl _
    · exact (M.adjacent u).reachable
    · exact hux.reachable
    · exact hux.reachable.trans (M.adjacent x).reachable

theorem pairingSquare_component_iso {G : SimpleGraph V} (M : PerfectPairing G)
    {u x : V} (hs : IsPairingSquare M u x) :
    Nonempty (squareGraph ≃g G.induce {z | G.Reachable u z}) := by
  classical
  have hdata := hs
  obtain ⟨hxu, hxv, h0, h1, h2, h3⟩ := hdata
  have hout := pairing_mate_outside M hxu hxv
  have hm0 := pairing_no_fixed M u
  have hm1 := pairing_no_fixed M x
  have hmx : M.mate u ≠ M.mate x := fun h => hxu (M.involutive.injective h).symm
  have hr (b : Bool × Bool) : G.Reachable u (squareVertex M u x b) := by
    apply (pairingSquare_reachable_iff M hs _).mpr
    rcases b with ⟨a,b⟩
    cases a <;> cases b <;> simp [squareVertex]
  let f : Bool × Bool → {z // G.Reachable u z} := fun b => ⟨squareVertex M u x b, hr b⟩
  have hi : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ he
    have hv := congrArg Subtype.val he
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp_all [f, squareVertex, eq_comm]
  have hsur : Function.Surjective f := by
    intro z
    rcases (pairingSquare_reachable_iff M hs z.val).mp z.property with h | h | h | h
    · exact ⟨(false,false), Subtype.ext h.symm⟩
    · exact ⟨(false,true), Subtype.ext h.symm⟩
    · exact ⟨(true,false), Subtype.ext h.symm⟩
    · exact ⟨(true,true), Subtype.ext h.symm⟩
  refine ⟨{toEquiv := Equiv.ofBijective f ⟨hi, hsur⟩, map_rel_iff' := ?_}⟩
  rintro ⟨a,b⟩ ⟨c,d⟩
  change G.Adj (squareVertex M u x (a,b)) (squareVertex M u x (c,d)) ↔ squareGraph.Adj (a,b) (c,d)
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [squareVertex, squareGraph, h0, h1, h2, h3, hxu, hxu.symm, hxv, hxv.symm,
      hout.1, hout.1.symm, hout.2, hout.2.symm, hm0, hm0.symm, hm1, hm1.symm, hmx, hmx.symm]

end DirectionA
