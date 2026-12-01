import DirectionA.EdgeRadius

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem edgeRadius_subset_core (G : SimpleGraph V) (C : Finset V) {u v : V}
    (hu : u ∈ C) (hv : v ∈ C) (hAdj : G.Adj u v) (n : ℕ) : edgeRadius G C u v n ⊆ C := by
  classical
  intro x hx
  obtain ⟨j, hj, hx⟩ := mem_biUnion.mp hx
  obtain ⟨e, he, rfl⟩ := mem_image.mp hx
  exact (edgeStates_valid G C hu hv hAdj j e he).2.1

/-- Every enumerated state has an actual short walk in the induced core graph. -/
theorem edgeStates_induced_walk (G : SimpleGraph V) (C : Finset V) {u v : V}
    (hu : u ∈ C) (hv : v ∈ C) (hAdj : G.Adj u v) (n : ℕ) :
    ∀ (e) (he : e ∈ edgeStates G C u v n), ∃ s : C, (s.val = u ∨ s.val = v) ∧
      ∃ p : (G.induce (C : Set V)).Walk s ⟨e.2, (edgeStates_valid G C hu hv hAdj n e he).2.1⟩,
        p.length ≤ n := by
  classical
  induction n with
  | zero =>
    intro e he
    simp only [edgeStates, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨⟨v, hv⟩, Or.inr rfl, .nil, by simp⟩
    · exact ⟨⟨u, hu⟩, Or.inl rfl, .nil, by simp⟩
  | succ n ih =>
    intro e he
    obtain ⟨q, hq, he⟩ := mem_biUnion.mp he
    obtain ⟨z, hz, hez⟩ := mem_image.mp he
    subst e
    obtain ⟨s, hs, p, hp⟩ := ih q hq
    have hqz : G.Adj q.2 z := (mem_filter.mp (mem_of_mem_erase hz)).2
    have hzC : z ∈ C := (mem_filter.mp (mem_of_mem_erase hz)).1
    have hqz' : (G.induce (C : Set V)).Adj
        (⟨q.2, (edgeStates_valid G C hu hv hAdj n q hq).2.1⟩ : C) ⟨z, hzC⟩ := hqz
    refine ⟨s, hs, p.concat hqz', ?_⟩
    rw [SimpleGraph.Walk.length_concat]
    exact Nat.add_le_add_right hp 1

theorem induced_walk_in_edgeRadius (G : SimpleGraph V) (C : Finset V) (u v : V)
    {x y : C} (p : (G.induce (C : Set V)).Walk x y) (n : ℕ)
    (hx : x.val ∈ edgeRadius G C u v n) : y.val ∈ edgeRadius G C u v (n + p.length) := by
  induction p generalizing n with
  | nil => simpa using hx
  | @cons a b c hab p ih =>
    have hb := edgeRadius_neighbor G C u v hx b.property hab
    have hh := ih (n + 1) hb
    simpa only [SimpleGraph.Walk.length_cons, Nat.add_assoc, Nat.add_comm 1] using hh

/-- Exact short-walk characterization: this finite set is the ordinary
edge-centred radius ball of the actual induced core graph. -/
theorem mem_edgeRadius_iff_walk (G : SimpleGraph V) (C : Finset V) {u v : V}
    (hu : u ∈ C) (hv : v ∈ C) (hAdj : G.Adj u v) (n : ℕ) (x : C) :
    x.val ∈ edgeRadius G C u v n ↔
      (∃ p : (G.induce (C : Set V)).Walk ⟨u, hu⟩ x, p.length ≤ n) ∨
      (∃ p : (G.induce (C : Set V)).Walk ⟨v, hv⟩ x, p.length ≤ n) := by
  classical
  constructor
  · intro hx
    obtain ⟨j, hj, hx⟩ := mem_biUnion.mp hx
    obtain ⟨e, he, hxe⟩ := mem_image.mp hx
    obtain ⟨s, hs, p, hp⟩ := edgeStates_induced_walk G C hu hv hAdj j e he
    have hjn : j ≤ n := by have hh := mem_range.mp hj; omega
    rcases hs with hs | hs
    · exact Or.inl ⟨p.copy (Subtype.ext hs) (Subtype.ext hxe), by simpa using hp.trans hjn⟩
    · exact Or.inr ⟨p.copy (Subtype.ext hs) (Subtype.ext hxe), by simpa using hp.trans hjn⟩
  · rintro (⟨p, hp⟩ | ⟨p, hp⟩)
    · have hh := induced_walk_in_edgeRadius G C u v p 0 (edgeRadius_endpoints G C u v 0).1
      exact edgeRadius_mono G C u v hp (by simpa using hh)
    · have hh := induced_walk_in_edgeRadius G C u v p 0 (edgeRadius_endpoints G C u v 0).2
      exact edgeRadius_mono G C u v hp (by simpa using hh)

end DirectionA
