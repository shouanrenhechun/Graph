import DirectionA.PairingDeletion

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def pairingOuterNeighbors (G : SimpleGraph V) (S : Finset V) : Finset V :=
  S.biUnion fun v => neighbors G univ v \ S

noncomputable def pairingExpansion {G : SimpleGraph V} (M : PerfectPairing G)
    (S : Finset V) : Finset V :=
  (S ∪ pairingOuterNeighbors G S) ∪ (pairingOuterNeighbors G S).image M.mate

theorem pairing_expansion_contains {G : SimpleGraph V} (M : PerfectPairing G) (S : Finset V) :
    S ⊆ pairingExpansion M S := fun _ hv => mem_union_left _ (mem_union_left _ hv)

theorem pairing_expansion_neighbor {G : SimpleGraph V} (M : PerfectPairing G) (S : Finset V)
    {u v : V} (hu : u ∈ S) (huv : G.Adj u v) : v ∈ pairingExpansion M S := by
  by_cases hv : v ∈ S
  · exact pairing_expansion_contains M S hv
  · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
      ⟨u,hu,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,huv⟩,hv⟩⟩))

theorem pairing_expansion_closed {G : SimpleGraph V} (M : PerfectPairing G) (S : Finset V)
    (hS : PairingClosed M S) : PairingClosed M (pairingExpansion M S) := by
  intro v hv
  rcases mem_union.mp hv with hv | hv
  · rcases mem_union.mp hv with hs | hn
    · exact pairing_expansion_contains M S (hS v hs)
    · exact mem_union_right _ (mem_image.mpr ⟨v,hn,rfl⟩)
  · obtain ⟨w,hw,he⟩ := mem_image.mp hv
    rw [← he,M.involutive w]
    exact mem_union_left _ (mem_union_right _ hw)

theorem pairing_external_degree_bound {G : SimpleGraph V} (M : PerfectPairing G)
    (Δ : ℕ) (hMax : MaxDegreeLE G Δ) (v : V) :
    ((neighbors G univ v).erase (M.mate v)).card ≤ Δ-1 := by
  have hm : M.mate v ∈ neighbors G univ v := mem_filter.mpr ⟨mem_univ _,M.adjacent v⟩
  have hc := card_erase_add_one hm
  have hd := hMax v
  unfold degreeIn at hd
  omega

theorem pairing_outer_neighbors_card {G : SimpleGraph V} (M : PerfectPairing G)
    (S : Finset V) (hS : PairingClosed M S) (Δ : ℕ) (hMax : MaxDegreeLE G Δ) :
    (pairingOuterNeighbors G S).card ≤ (Δ-1)*S.card := by
  have hl : ∀ v ∈ S, (neighbors G univ v \ S).card ≤ Δ-1 := by
    intro v hv
    apply (card_le_card (show neighbors G univ v \ S ⊆ (neighbors G univ v).erase (M.mate v) from ?_)).trans
      (pairing_external_degree_bound M Δ hMax v)
    intro w hw
    obtain ⟨hwn,hws⟩ := mem_sdiff.mp hw
    exact mem_erase.mpr ⟨(fun he => hws (he ▸ hS v hv)),hwn⟩
  calc
    _ ≤ ∑ v ∈ S, (neighbors G univ v \ S).card := card_biUnion_le
    _ ≤ ∑ _v ∈ S, (Δ-1) := sum_le_sum hl
    _ = _ := by simp [Nat.mul_comm]

/-- Closing the external neighborhood under the matching costs at most
2 Delta - 1 per original vertex, since each mate already belongs to S. -/
theorem pairing_expansion_card {G : SimpleGraph V} (M : PerfectPairing G)
    (S : Finset V) (hS : PairingClosed M S) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hMax : MaxDegreeLE G Δ) : (pairingExpansion M S).card ≤ (2*Δ-1)*S.card := by
  have hn := pairing_outer_neighbors_card M S hS Δ hMax
  have h1 := card_union_le S (pairingOuterNeighbors G S)
  have h2 := card_union_le (S ∪ pairingOuterNeighbors G S) ((pairingOuterNeighbors G S).image M.mate)
  rw [card_image_of_injective _ M.involutive.injective] at h2
  have he : 2*(Δ-1)+1 = 2*Δ-1 := by omega
  change (S ∪ pairingOuterNeighbors G S ∪ (pairingOuterNeighbors G S).image M.mate).card ≤ _
  nlinarith

end DirectionA
