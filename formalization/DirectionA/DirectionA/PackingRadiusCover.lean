import DirectionA.EdgeRadiusWalks

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]

theorem swapBlock_subset_edgeRadius_one (G : SimpleGraph V) (C : Finset V) (a b : V) :
    swapBlock G C a b ⊆ edgeRadius G C a b 1 := by
  classical
  intro x hx
  rcases mem_insert.mp hx with hxa | hx
  · subst x
    exact (edgeRadius_endpoints G C a b 1).1
  rcases mem_insert.mp hx with hxb | hx
  · subst x
    exact (edgeRadius_endpoints G C a b 1).2
  rcases mem_union.mp hx with hx | hx
  · exact edgeRadius_neighbor G C a b (edgeRadius_endpoints G C a b 0).1
      (mem_filter.mp hx).1 (mem_filter.mp hx).2
  · exact edgeRadius_neighbor G C a b (edgeRadius_endpoints G C a b 0).2
      (mem_filter.mp hx).1 (mem_filter.mp hx).2

theorem swapBlock_member_endpoints_radius (G : SimpleGraph V) (C : Finset V) (a b : V)
    {u v x : V} (hu : u ∈ C) (hv : v ∈ C) (hAdj : G.Adj u v) (n : ℕ)
    (hx : x ∈ swapBlock G C u v) (hxr : x ∈ edgeRadius G C a b n) :
    u ∈ edgeRadius G C a b (n + 2) ∧ v ∈ edgeRadius G C a b (n + 2) := by
  classical
  rcases mem_insert.mp hx with rfl | hx
  · exact ⟨edgeRadius_mono G C a b (by omega : n ≤ n + 2) hxr,
      edgeRadius_mono G C a b (by omega : n + 1 ≤ n + 2) (edgeRadius_neighbor G C a b hxr hv hAdj)⟩
  rcases mem_insert.mp hx with rfl | hx
  · exact ⟨edgeRadius_mono G C a b (by omega : n + 1 ≤ n + 2) (edgeRadius_neighbor G C a b hxr hu hAdj.symm),
      edgeRadius_mono G C a b (by omega : n ≤ n + 2) hxr⟩
  rcases mem_union.mp hx with hx | hx
  · have hur := edgeRadius_neighbor G C a b hxr hu (mem_filter.mp hx).2.symm
    exact ⟨edgeRadius_mono G C a b (by omega : n + 1 ≤ n + 2) hur,
      edgeRadius_neighbor G C a b hur hv hAdj⟩
  · have hvr := edgeRadius_neighbor G C a b hxr hv (mem_filter.mp hx).2.symm
    exact ⟨edgeRadius_neighbor G C a b hvr hu hAdj.symm,
      edgeRadius_mono G C a b (by omega : n + 1 ≤ n + 2) hvr⟩

theorem overlapping_blocks_radius_three (G : SimpleGraph V) (C : Finset V) (a b : V)
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) (hAdj : G.Adj u v)
    (hmeet : (swapBlock G C u v ∩ swapBlock G C a b).Nonempty) :
    u ∈ edgeRadius G C a b 3 ∧ v ∈ edgeRadius G C a b 3 := by
  obtain ⟨x, hx⟩ := hmeet
  exact swapBlock_member_endpoints_radius G C a b hu hv hAdj 1 (mem_inter.mp hx).1
    (swapBlock_subset_edgeRadius_one G C a b (mem_inter.mp hx).2)

noncomputable def candidateEndpoints (E : Finset ι) (u v : ι → V) : Finset V :=
  E.biUnion fun i => {u i, v i}

theorem packing_endpoints_radius_cover (G : SimpleGraph V) (C : Finset V)
    (E s : Finset ι) (u v : ι → V)
    (hu : ∀ i ∈ E, u i ∈ C) (hv : ∀ i ∈ E, v i ∈ C) (hAdj : ∀ i ∈ E, G.Adj (u i) (v i))
    (hcover : ∀ i ∈ E, ∃ j ∈ s, (swapBlock G C (u i) (v i) ∩ swapBlock G C (u j) (v j)).Nonempty) :
    candidateEndpoints E u v ⊆ s.biUnion (fun j => edgeRadius G C (u j) (v j) 3) := by
  classical
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
  obtain ⟨j, hj, hmeet⟩ := hcover i hi
  have hh := overlapping_blocks_radius_three G C (u j) (v j) (hu i hi) (hv i hi) (hAdj i hi) hmeet
  refine mem_biUnion.mpr ⟨j, hj, ?_⟩
  simp only [mem_insert, mem_singleton] at hxi
  rcases hxi with rfl | rfl
  · exact hh.1
  · exact hh.2

theorem radiusThreeCost_nat_cast (D : ℕ) (hD : 1 ≤ D) :
    ((2 * ∑ j ∈ range 4, (D - 1)^j : ℕ) : ℝ) = radiusThreeCost D := by
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_pow,
    Nat.cast_sub hD, Nat.cast_one, radiusThreeCost]

theorem edgeRadius_three_card_real (G : SimpleGraph V) (C : Finset V) {u v : V}
    (hu : u ∈ C) (hv : v ∈ C) (hAdj : G.Adj u v) (D : ℕ) (hD1 : 1 ≤ D)
    (hD : ∀ x ∈ C, degreeIn G C x ≤ D) :
    ((edgeRadius G C u v 3).card : ℝ) ≤ radiusThreeCost D := by
  rw [← radiusThreeCost_nat_cast D hD1]
  exact_mod_cast edgeRadius_card_bound G C hu hv hAdj D 3 hD

/-- The h_* |F| vertex bound from the actual overlap certificate. -/
theorem packing_endpoints_card_bound (G : SimpleGraph V) (C : Finset V) (D : ℕ) (hD1 : 1 ≤ D)
    (hD : ∀ x ∈ C, degreeIn G C x ≤ D) (E s : Finset ι) (hs : s ⊆ E) (u v : ι → V)
    (hu : ∀ i ∈ E, u i ∈ C) (hv : ∀ i ∈ E, v i ∈ C) (hAdj : ∀ i ∈ E, G.Adj (u i) (v i))
    (hcover : ∀ i ∈ E, ∃ j ∈ s, (swapBlock G C (u i) (v i) ∩ swapBlock G C (u j) (v j)).Nonempty) :
    ((candidateEndpoints E u v).card : ℝ) ≤ radiusThreeCost D * (s.card : ℝ) := by
  classical
  have hc := card_le_card (packing_endpoints_radius_cover G C E s u v hu hv hAdj hcover)
  have hb := card_biUnion_le (s := s) (t := fun j => edgeRadius G C (u j) (v j) 3)
  have hsum : (∑ j ∈ s, ((edgeRadius G C (u j) (v j) 3).card : ℝ)) ≤
      ∑ _j ∈ s, radiusThreeCost D := by
    apply sum_le_sum
    intro j hj
    exact edgeRadius_three_card_real G C (hu j (hs hj)) (hv j (hs hj)) (hAdj j (hs hj)) D hD1 hD
  have hcR : ((candidateEndpoints E u v).card : ℝ) ≤
      ∑ j ∈ s, ((edgeRadius G C (u j) (v j) 3).card : ℝ) := by exact_mod_cast hc.trans hb
  simpa only [sum_const, nsmul_eq_mul, mul_comm] using hcR.trans hsum

/-- Restriction to a good-core set leaves a contained local block unchanged. -/
theorem swapBlock_restrict_eq (G : SimpleGraph V) (C S : Finset V) (hS : S ⊆ C)
    (u v : V) (hblock : swapBlock G C u v ⊆ S) : swapBlock G S u v = swapBlock G C u v := by
  classical
  have hNu : neighbors G S u = neighbors G C u := by
    ext x
    simp only [neighbors, mem_filter]
    constructor
    · rintro ⟨hx, ha⟩; exact ⟨hS hx, ha⟩
    · rintro ⟨hx, ha⟩
      have hxB : x ∈ swapBlock G C u v :=
        mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hx, ha⟩)))
      exact ⟨hblock hxB, ha⟩
  have hNv : neighbors G S v = neighbors G C v := by
    ext x
    simp only [neighbors, mem_filter]
    constructor
    · rintro ⟨hx, ha⟩; exact ⟨hS hx, ha⟩
    · rintro ⟨hx, ha⟩
      have hxB : x ∈ swapBlock G C u v :=
        mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hx, ha⟩)))
      exact ⟨hblock hxB, ha⟩
  simp only [swapBlock, hNu, hNv]

/-- Use the degree bound of a good-core set, while the packing certificate
continues to refer to the original full-core blocks. -/
theorem packing_endpoints_card_bound_restrict (G : SimpleGraph V) (C S : Finset V) (hS : S ⊆ C)
    (D : ℕ) (hD1 : 1 ≤ D) (hD : ∀ x ∈ S, degreeIn G S x ≤ D)
    (E s : Finset ι) (hs : s ⊆ E) (u v : ι → V)
    (hAdj : ∀ i ∈ E, G.Adj (u i) (v i))
    (hblock : ∀ i ∈ E, swapBlock G C (u i) (v i) ⊆ S)
    (hcover : ∀ i ∈ E, ∃ j ∈ s, (swapBlock G C (u i) (v i) ∩ swapBlock G C (u j) (v j)).Nonempty) :
    ((candidateEndpoints E u v).card : ℝ) ≤ radiusThreeCost D * (s.card : ℝ) := by
  have huS : ∀ i ∈ E, u i ∈ S := fun i hi => hblock i hi (mem_insert_self _ _)
  have hvS : ∀ i ∈ E, v i ∈ S := fun i hi => hblock i hi (mem_insert_of_mem (mem_insert_self _ _))
  apply packing_endpoints_card_bound G S D hD1 hD E s hs u v huS hvS hAdj
  intro i hi
  obtain ⟨j, hj, hm⟩ := hcover i hi
  refine ⟨j, hj, ?_⟩
  rwa [swapBlock_restrict_eq G C S hS (u i) (v i) (hblock i hi),
    swapBlock_restrict_eq G C S hS (u j) (v j) (hblock j (hs hj))]

end DirectionA
