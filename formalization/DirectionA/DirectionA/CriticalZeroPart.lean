import DirectionA.CriticalCoreComponents

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def criticalZeroVertices {G : SimpleGraph V} (K : Allocation G) : Finset V :=
  criticalZeroCore K ∪ (criticalZeroCore K).biUnion K.part

theorem allocation_block_card {G : SimpleGraph V} (K : Allocation G) (T : Finset V)
    (hTC : T ⊆ K.C) :
    (T ∪ T.biUnion K.part).card = ∑ v ∈ T, ((K.part v).card + 1) := by
  have hd : Disjoint T (T.biUnion K.part) := by
    apply disjoint_left.mpr
    intro x hx hq
    obtain ⟨v,hv,hxv⟩ := mem_biUnion.mp hq
    exact disjoint_left.mp K.disjoint (hTC hx) (K.part_subset v (hTC hv) hxv)
  rw [card_union_of_disjoint hd,card_biUnion (by
    intro v hv w hw hn; exact K.part_disjoint v (hTC hv) w (hTC hw) hn),sum_add_distrib]
  simp
  omega

theorem critical_zero_card {G : SimpleGraph V} (K : Allocation G) :
    (criticalZeroVertices K).card = 2 * (criticalZeroCore K).card := by
  rw [criticalZeroVertices,allocation_block_card K (criticalZeroCore K) (by exact filter_subset _ _)]
  have he : (∑ v ∈ criticalZeroCore K, ((K.part v).card + 1)) =
      ∑ _v ∈ criticalZeroCore K, (2 : ℕ) := by
    apply sum_congr rfl
    intro v hv
    rw [(mem_filter.mp hv).2]
  rw [he]
  simp [Nat.mul_comm]

theorem critical_zero_no_isolates {G : SimpleGraph V} (K : Allocation G) :
    NoIsolates (G.induce (criticalZeroVertices K : Set V)) := by
  intro x
  rcases mem_union.mp x.property with hx | hx
  · obtain ⟨q,hq⟩ := K.part_nonempty x.val (mem_filter.mp hx).1
    have hqW : q ∈ criticalZeroVertices K :=
      mem_union_right _ (mem_biUnion.mpr ⟨x.val,hx,hq⟩)
    exact ⟨⟨q,hqW⟩,K.part_adj x.val (mem_filter.mp hx).1 q hq⟩
  · obtain ⟨c,hc,hxc⟩ := mem_biUnion.mp hx
    exact ⟨⟨c,mem_union_left _ hc⟩,(K.part_adj c (mem_filter.mp hc).1 x.val hxc).symm⟩

theorem critical_positive_avoids_zero_vertices {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) :
    ∀ s ∈ criticalPositiveCore K, ∀ x ∈ criticalZeroVertices K, ¬ G.Adj s x := by
  intro s hs x hx hadj
  have hsC := (mem_filter.mp hs).1
  rcases mem_union.mp hx with hxZ | hxP
  · have hh := (critical_core_edge_types K hK k hMax heq hsC (mem_filter.mp hxZ).1 hadj).2.1
    have h1 := (mem_filter.mp hxZ).2
    omega
  · obtain ⟨z,hz,hxz⟩ := mem_biUnion.mp hxP
    have hzC := (mem_filter.mp hz).1
    have hxQ := K.part_subset z hzC hxz
    have hn : x ∈ neighbors G univ s := mem_filter.mpr ⟨mem_univ _,hadj⟩
    rw [critical_positive_saturated K hK k hMax heq hs] at hn
    rcases mem_union.mp hn with hxC | hxS
    · exact disjoint_left.mp K.disjoint (mem_filter.mp hxC).1 hxQ
    · have hsz : s ≠ z := by
        intro he
        have h1 := (mem_filter.mp hz).2
        have h2 := (mem_filter.mp hs).2
        rw [he] at h2
        omega
      exact disjoint_left.mp (K.part_disjoint s hsC z hzC hsz) hxS hxz

/-- Replacing zero-weight cores by any dominating set of their whole blocks
would give an ordinary dominating set in the original graph. -/
theorem critical_zero_replacement {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2)
    (D : Finset {x // x ∈ (criticalZeroVertices K : Set V)})
    (hD : Dominates (G.induce (criticalZeroVertices K : Set V)) D) :
    (criticalZeroCore K).card ≤ D.card := by
  let S := criticalPositiveCore K
  let B : Finset V := D.image Subtype.val ∪ S
  have hdom : Dominates G B := by
    intro v hvB
    by_cases hvW : v ∈ criticalZeroVertices K
    · have hn : (⟨v,hvW⟩ : {x // x ∈ (criticalZeroVertices K : Set V)}) ∉ D := by
        intro hvD
        exact hvB (mem_union_left _ (mem_image.mpr ⟨⟨v,hvW⟩,hvD,rfl⟩))
      obtain ⟨w,hw,hwv⟩ := hD ⟨v,hvW⟩ hn
      exact ⟨w.val,mem_union_left _ (mem_image.mpr ⟨w,hw,rfl⟩),hwv⟩
    · have hvCQ : v ∈ K.C ∪ K.Q := by rw [K.union_eq]; exact mem_univ _
      rcases mem_union.mp hvCQ with hvC | hvQ
      · have hp : v ∈ criticalZeroCore K ∪ S := by
          rw [(critical_core_partition K hK k hMax heq).1]
          exact hvC
        rcases mem_union.mp hp with hz | hs
        · exact (hvW (mem_union_left _ hz)).elim
        · exact (hvB (mem_union_right _ hs)).elim
      · obtain ⟨c,hc,hvc⟩ := exists_part_owner K hvQ
        have hp : c ∈ criticalZeroCore K ∪ S := by
          rw [(critical_core_partition K hK k hMax heq).1]
          exact hc
        rcases mem_union.mp hp with hz | hs
        · exact (hvW (mem_union_right _ (mem_biUnion.mpr ⟨c,hz,hvc⟩))).elim
        · exact ⟨c,mem_union_right _ hs,K.part_adj c hc v hvc⟩
  have hmin := hK.1.2 B hdom
  have hcard : K.C.card = (criticalZeroCore K).card + S.card := by
    rw [← (critical_core_partition K hK k hMax heq).1,
      card_union_of_disjoint (critical_core_partition K hK k hMax heq).2]
  have hB : B.card ≤ D.card + S.card := by
    have hh := card_union_le (D.image Subtype.val) S
    rw [card_image_of_injective _ Subtype.val_injective] at hh
    exact hh
  omega

theorem critical_zero_half_lower {G : SimpleGraph V} (K : Allocation G)
    (hK : IsLeastEdgeMinimumCore G K.C) (k : ℕ) (hMax : MaxDegreeLE G (2*k+3))
    (heq : (gammaK G k : ℝ) = (Fintype.card V : ℝ)/2) :
    ∀ D : Finset {x // x ∈ (criticalZeroVertices K : Set V)},
      Dominates (G.induce (criticalZeroVertices K : Set V)) D →
      Fintype.card {x // x ∈ (criticalZeroVertices K : Set V)} ≤ 2 * D.card := by
  intro D hD
  have hh := critical_zero_replacement K hK k hMax heq D hD
  have hc : Fintype.card {x // x ∈ (criticalZeroVertices K : Set V)} =
      2 * (criticalZeroCore K).card := by simpa using critical_zero_card K
  rw [hc]
  exact Nat.mul_le_mul_left 2 hh

end DirectionA
