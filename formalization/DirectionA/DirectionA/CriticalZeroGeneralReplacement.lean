import DirectionA.GraphDeletionTransfer
import DirectionA.CriticalZeroCoreReplacement

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A prescribed independent family in the single-part blocks extends to an
independent ordinary optimum there, even away from global half equality. -/
theorem critical_zero_forced_family {G : SimpleGraph V} (K : Allocation G)
    (hK : IsMinimumDominatingCore G K.C) (Y : Finset V) (hY : Y ⊆ criticalZeroVertices K)
    (hind : ∀ y ∈ Y, ∀ z ∈ Y, ¬ G.Adj y z) :
    ∃ I : Finset V, Y ⊆ I ∧ I ⊆ criticalZeroVertices K ∧
      (∀ y ∈ I, ∀ z ∈ I, ¬ G.Adj y z) ∧
      (∀ z ∈ criticalZeroVertices K, z ∉ I → ∃ i ∈ I, G.Adj i z) ∧
      I.card = (criticalZeroCore K).card := by
  let W := criticalZeroVertices K
  let H := G.induce (W : Set V)
  let S : Finset {v // v ∈ (W : Set V)} := univ.filter fun v => v.val ∈ Y
  obtain ⟨M⟩ := ordinary_half_exists_pairing H (critical_zero_no_isolates K)
    (minimum_core_single_part_half_lower K hK)
  have hi : ∀ v ∈ S, ∀ w ∈ S, ¬ H.Adj v w := fun v hv w hw =>
    hind v.val (mem_filter.mp hv).2 w.val (mem_filter.mp hw).2
  obtain ⟨D,hSD,hdom,hdeg,_,hcard⟩ := pairing_forced_selection M 0 S
    ((degenerate_zero_iff_independent H S).mpr hi)
    (fun v hv hm => hi v hv _ hm (M.adjacent v))
  have hlow := minimum_core_single_part_replacement K hK D hdom
  have hn : Fintype.card {v // v ∈ (W : Set V)} = 2*(criticalZeroCore K).card := by
    simpa [W] using critical_zero_card K
  refine ⟨D.image Subtype.val,?_,?_,?_,?_,?_⟩
  · intro y hy
    exact mem_image.mpr ⟨⟨y,hY hy⟩,hSD (mem_filter.mpr ⟨mem_univ _,hy⟩),rfl⟩
  · intro y hy
    obtain ⟨v,_,rfl⟩ := mem_image.mp hy
    exact v.property
  · intro y hy z hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    exact (degenerate_zero_iff_independent H D).mp hdeg v hv w hw
  · intro z hz hnD
    obtain ⟨w,hw,hwz⟩ := hdom ⟨z,hz⟩ (fun hh => hnD (mem_image.mpr ⟨⟨z,hz⟩,hh,rfl⟩))
    exact ⟨w.val,mem_image.mpr ⟨w,hw,rfl⟩,hwz⟩
  · rw [card_image_of_injective _ Subtype.val_injective]
    rw [hn] at hcard
    omega

theorem critical_good_avoids_zero {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G (2*k+3))
    {c y : V} (hc : c ∈ criticalGoodCores K k) (hy : y ∈ criticalZeroVertices K) :
    ¬ G.Adj c y := by
  intro hcy
  obtain ⟨hcC,ha,_⟩ := mem_filter.mp hc
  rcases mem_union.mp hy with hz | hp
  · obtain ⟨hyC,hy1⟩ := mem_filter.mp hz
    have hh := least_edge_allocation_one_part_isolated K hK hyC hy1
    have hd : 0 < degreeIn G K.C y := card_pos.mpr ⟨c,mem_filter.mpr ⟨hcC,hcy.symm⟩⟩
    omega
  · obtain ⟨z,hz,hyz⟩ := mem_biUnion.mp hp
    obtain ⟨hzC,hz1⟩ := mem_filter.mp hz
    have hn : y ∈ neighbors G univ c := mem_filter.mpr ⟨mem_univ _,hcy⟩
    rw [critical_good_saturated K k hMax hc] at hn
    rcases mem_union.mp hn with hyC | hyc
    · exact disjoint_left.mp K.disjoint (mem_filter.mp hyC).1 (K.part_subset z hzC hyz)
    · have hne : c ≠ z := fun he => by subst z; omega
      exact disjoint_left.mp (K.part_disjoint c hcC z hzC hne) hyc hyz

end DirectionA
