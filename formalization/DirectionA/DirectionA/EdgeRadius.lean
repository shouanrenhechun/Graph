import DirectionA.DefectPacking

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Directed edge states; each step excludes the immediately preceding vertex. -/
noncomputable def edgeStates (G : SimpleGraph V) (C : Finset V) (u v : V) : ℕ → Finset (V × V)
  | 0 => {(u, v), (v, u)}
  | n + 1 => (edgeStates G C u v n).biUnion fun e =>
      ((neighbors G C e.2).erase e.1).image fun z => (e.2, z)

noncomputable def edgeRadius (G : SimpleGraph V) (C : Finset V) (u v : V) (n : ℕ) : Finset V :=
  (range (n + 1)).biUnion fun j => (edgeStates G C u v j).image Prod.snd

theorem edgeStates_valid (G : SimpleGraph V) (C : Finset V) {u v : V}
    (hu : u ∈ C) (hv : v ∈ C) (hAdj : G.Adj u v) (n : ℕ) :
    ∀ e ∈ edgeStates G C u v n, e.1 ∈ C ∧ e.2 ∈ C ∧ G.Adj e.1 e.2 := by
  classical
  induction n with
  | zero =>
    intro e he
    simp only [edgeStates, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨hu, hv, hAdj⟩
    · exact ⟨hv, hu, hAdj.symm⟩
  | succ n ih =>
    intro e he
    obtain ⟨p, hp, he⟩ := mem_biUnion.mp he
    obtain ⟨z, hz, rfl⟩ := mem_image.mp he
    have hzN := (mem_erase.mp hz).2
    exact ⟨(ih p hp).2.1, (mem_filter.mp hzN).1, (mem_filter.mp hzN).2⟩

theorem edgeStates_card_step (G : SimpleGraph V) (C : Finset V) {u v : V}
    (hu : u ∈ C) (hv : v ∈ C) (hAdj : G.Adj u v) (D n : ℕ)
    (hD : ∀ x ∈ C, degreeIn G C x ≤ D) :
    (edgeStates G C u v (n + 1)).card ≤ (edgeStates G C u v n).card * (D - 1) := by
  classical
  change ((edgeStates G C u v n).biUnion fun e =>
    ((neighbors G C e.2).erase e.1).image fun z => (e.2, z)).card ≤
      (edgeStates G C u v n).card * (D - 1)
  calc
    _ ≤ ∑ e ∈ edgeStates G C u v n,
        (((neighbors G C e.2).erase e.1).image fun z => (e.2, z)).card := card_biUnion_le
    _ ≤ ∑ _e ∈ edgeStates G C u v n, (D - 1) := by
      apply sum_le_sum
      intro e he
      have hh := edgeStates_valid G C hu hv hAdj n e he
      have hp : e.1 ∈ neighbors G C e.2 := mem_filter.mpr ⟨hh.1, hh.2.2.symm⟩
      have hd := hD e.2 hh.2.1
      exact (card_image_le).trans (by rw [card_erase_of_mem hp]; exact Nat.sub_le_sub_right hd 1)
    _ = _ := by simp [Nat.mul_comm]

theorem edgeStates_card_bound (G : SimpleGraph V) (C : Finset V) {u v : V}
    (hu : u ∈ C) (hv : v ∈ C) (hAdj : G.Adj u v) (D n : ℕ)
    (hD : ∀ x ∈ C, degreeIn G C x ≤ D) :
    (edgeStates G C u v n).card ≤ 2 * (D - 1)^n := by
  induction n with
  | zero => simp only [edgeStates, pow_zero, mul_one]; exact card_le_two
  | succ n ih =>
    have hh := edgeStates_card_step G C hu hv hAdj D n hD
    calc
      _ ≤ (2 * (D - 1)^n) * (D - 1) := hh.trans (Nat.mul_le_mul_right _ ih)
      _ = _ := by rw [pow_succ]; ring

theorem edgeRadius_card_bound (G : SimpleGraph V) (C : Finset V) {u v : V}
    (hu : u ∈ C) (hv : v ∈ C) (hAdj : G.Adj u v) (D n : ℕ)
    (hD : ∀ x ∈ C, degreeIn G C x ≤ D) :
    (edgeRadius G C u v n).card ≤ 2 * ∑ j ∈ range (n + 1), (D - 1)^j := by
  classical
  unfold edgeRadius
  calc
    _ ≤ ∑ j ∈ range (n + 1), ((edgeStates G C u v j).image Prod.snd).card := card_biUnion_le
    _ ≤ ∑ j ∈ range (n + 1), 2 * (D - 1)^j := by
      apply sum_le_sum
      intro j hj
      exact card_image_le.trans (edgeStates_card_bound G C hu hv hAdj D j hD)
    _ = _ := by rw [mul_sum]

theorem edgeRadius_mono (G : SimpleGraph V) (C : Finset V) (u v : V) {n m : ℕ} (hnm : n ≤ m) :
    edgeRadius G C u v n ⊆ edgeRadius G C u v m := by
  classical
  intro x hx
  obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨j, mem_range.mpr (by have hh := mem_range.mp hj; omega), hxj⟩

theorem edgeRadius_endpoints (G : SimpleGraph V) (C : Finset V) (u v : V) (n : ℕ) :
    u ∈ edgeRadius G C u v n ∧ v ∈ edgeRadius G C u v n := by
  classical
  constructor
  · exact mem_biUnion.mpr ⟨0, mem_range.mpr (by omega),
      mem_image.mpr ⟨(v, u), by simp [edgeStates], rfl⟩⟩
  · exact mem_biUnion.mpr ⟨0, mem_range.mpr (by omega),
      mem_image.mpr ⟨(u, v), by simp [edgeStates], rfl⟩⟩

theorem edgeStates_first_in_radius (G : SimpleGraph V) (C : Finset V) (u v : V) (n : ℕ) :
    ∀ e ∈ edgeStates G C u v n, e.1 ∈ edgeRadius G C u v n := by
  classical
  cases n with
  | zero =>
    intro e he
    simp only [edgeStates, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact (edgeRadius_endpoints G C u v 0).1
    · exact (edgeRadius_endpoints G C u v 0).2
  | succ n =>
    intro e he
    obtain ⟨p, hp, he⟩ := mem_biUnion.mp he
    obtain ⟨z, hz, rfl⟩ := mem_image.mp he
    exact mem_biUnion.mpr ⟨n, mem_range.mpr (by omega), mem_image.mpr ⟨p, hp, rfl⟩⟩

theorem edgeRadius_neighbor (G : SimpleGraph V) (C : Finset V) (u v : V) {n : ℕ} {x y : V}
    (hx : x ∈ edgeRadius G C u v n) (hy : y ∈ C) (hxy : G.Adj x y) :
    y ∈ edgeRadius G C u v (n + 1) := by
  classical
  obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
  obtain ⟨e, he, hxe⟩ := mem_image.mp hxj
  have hjn : j ≤ n := by have hh := mem_range.mp hj; omega
  by_cases hyp : y = e.1
  · rw [hyp]
    exact edgeRadius_mono G C u v (by omega : j ≤ n + 1) (edgeStates_first_in_radius G C u v j e he)
  · have hm : (e.2, y) ∈ edgeStates G C u v (j + 1) := by
      apply mem_biUnion.mpr
      refine ⟨e, he, mem_image.mpr ⟨y, ?_, rfl⟩⟩
      exact mem_erase.mpr ⟨hyp, mem_filter.mpr ⟨hy, by simpa only [hxe] using hxy⟩⟩
    exact mem_biUnion.mpr ⟨j + 1, mem_range.mpr (by omega), mem_image.mpr ⟨(e.2, y), hm, rfl⟩⟩

end DirectionA
