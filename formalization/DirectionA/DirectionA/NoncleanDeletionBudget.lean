import DirectionA.GoodCoreParameters

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ownedCoreDeletion_mono {G : SimpleGraph V} (K : Allocation G) {X Y : Finset V}
    (hXY : X ⊆ Y) : ownedCoreDeletion K X ⊆ ownedCoreDeletion K Y := by
  classical
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · exact mem_union_left _ (hXY hx)
  · obtain ⟨c, hc, hx⟩ := mem_biUnion.mp hx
    exact mem_union_right _ (mem_biUnion.mpr ⟨c, hXY hc, hx⟩)

theorem ownedCoreDeletion_union {G : SimpleGraph V} (K : Allocation G) (X Y : Finset V) :
    ownedCoreDeletion K (X ∪ Y) = ownedCoreDeletion K X ∪ ownedCoreDeletion K Y := by
  classical
  simp only [ownedCoreDeletion]
  ext x
  simp only [mem_union, mem_biUnion]
  constructor
  · rintro ((hx | hx) | ⟨c, hc, hxc⟩)
    · exact Or.inl (Or.inl hx)
    · exact Or.inr (Or.inl hx)
    · rcases hc with hc | hc
      · exact Or.inl (Or.inr ⟨c, hc, hxc⟩)
      · exact Or.inr (Or.inr ⟨c, hc, hxc⟩)
  · rintro ((hx | ⟨c, hc, hxc⟩) | (hx | ⟨c, hc, hxc⟩))
    · exact Or.inl (Or.inl hx)
    · exact Or.inr ⟨c, Or.inl hc, hxc⟩
    · exact Or.inl (Or.inr hx)
    · exact Or.inr ⟨c, Or.inr hc, hxc⟩

theorem nearBadGood_owned_card {G : SimpleGraph V} (K : Allocation G) (S : Finset V) (hS : S ⊆ K.C)
    (D A : ℕ) (hD : ∀ x ∈ S, degreeIn G K.C x ≤ D)
    (hA : ∀ x ∈ S, (K.part x).card + 1 ≤ A) :
    (ownedCoreDeletion K (nearBadGood G K.C S)).card ≤
      A * D * ∑ b ∈ K.C \ S, degreeIn G K.C b := by
  have ho := ownedCoreDeletion_card K (nearBadGood G K.C S) A (fun x hx => hA x (mem_inter.mp hx).1)
  have hn := nearBadGood_card_bound G K.C S hS D hD
  have hm := Nat.mul_le_mul_left A hn
  simpa only [Nat.mul_assoc] using ho.trans hm

/-- Instantiate the exchange-stage certificate using the actual good cores
and the complete optimizer set, without external parameter assumptions. -/
theorem eligible_good_deletion_sixth_power {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) :
    ((ownedCoreDeletion K (candidateEndpoints (eligibleDefectEdges G K.C (goodCores K Δ k))
      Prod.fst Prod.snd)).card : ℝ) ≤ 32 * (Δ : ℝ)^6 * selectionGap K k := by
  let S := goodCores K Δ k
  let E := eligibleDefectEdges G K.C S
  have hp := good_uniform_parameter_bounds Δ k hlarge
  have hE : ∀ e ∈ E, e.1 ∈ K.C ∧ e.2 ∈ K.C ∧ G.Adj e.1 e.2 ∧
      closedWithin G K.C e.1 ≠ closedWithin G K.C e.2 ∧ swapBlock G K.C e.1 e.2 ⊆ S :=
    fun e he => (mem_eligibleDefectEdges G K.C S e).mp he
  have hgu : ∀ e ∈ E, e.1 ∈ S := fun e he => (hE e he).2.2.2.2 (mem_insert_self _ _)
  have hgv : ∀ e ∈ E, e.2 ∈ S := fun e he => (hE e he).2.2.2.2 (mem_insert_of_mem (mem_insert_self _ _))
  exact candidate_owned_deletion_sixth_power K Δ k (goodDegreeBound Δ k) (goodSizeCap Δ k)
    (goodWeightFloor Δ k) S sdiff_subset hp.1 hp.2.1 (good_restricted_degree_bound K Δ k hlarge)
    hp.2.2.1 hp.2.2.2 E Prod.fst Prod.snd
    (fun e he => (hE e he).1) (fun e he => (hE e he).2.1) (fun e he => (hE e he).2.2.1)
    (fun e he => (good_core_data K Δ k hlarge (hgu e he)).1)
    (fun e he => (good_core_data K Δ k hlarge (hgv e he)).1)
    (fun e he => (good_core_data K Δ k hlarge (hgu e he)).2.1)
    (fun e he => (good_core_data K Δ k hlarge (hgv e he)).2.1)
    (fun e he => (good_core_data K Δ k hlarge (hgu e he)).2.2.1)
    (fun e he => (good_core_data K Δ k hlarge (hgv e he)).2.2.1)
    (fun e he => (hE e he).2.2.2.1) (fun e he => (hE e he).2.2.2.2)
    (fun x hx => (good_core_data K Δ k hlarge (eligible_endpoints_good G K.C S hx)).2.2.2)

noncomputable def noncleanCoreDeletion {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) : Finset V :=
  ownedCoreDeletion K (nonCleanGood G K.C (goodCores K Δ k))

/-- O.14's good-core structural deletion cost now covers every original
non-clean good vertex, rather than only a prespecified candidate subset. -/
theorem nonclean_good_deletion_bound {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) :
    ((noncleanCoreDeletion K Δ k).card : ℝ) ≤
      (goodSizeCap Δ k : ℝ) * goodDegreeBound Δ k *
        (∑ b ∈ badCores K Δ k, (degreeIn G K.C b : ℝ)) +
      32 * (Δ : ℝ)^6 * selectionGap K k := by
  classical
  let S := goodCores K Δ k
  let E := eligibleDefectEdges G K.C S
  have hsub := ownedCoreDeletion_mono K (nonCleanGood_cover G K.C S sdiff_subset)
  rw [ownedCoreDeletion_union] at hsub
  have hc := (card_le_card hsub).trans (card_union_le (ownedCoreDeletion K (nearBadGood G K.C S))
    (ownedCoreDeletion K (candidateEndpoints E Prod.fst Prod.snd)))
  have hn := nearBadGood_owned_card K S sdiff_subset (goodDegreeBound Δ k) (goodSizeCap Δ k)
    (fun x hx => (good_core_data K Δ k hlarge hx).2.1)
    (fun x hx => (good_core_data K Δ k hlarge hx).2.2.2)
  rw [bad_complement_good K Δ k] at hn
  have hnR : ((ownedCoreDeletion K (nearBadGood G K.C S)).card : ℝ) ≤
      (goodSizeCap Δ k : ℝ) * goodDegreeBound Δ k *
        (∑ b ∈ badCores K Δ k, (degreeIn G K.C b : ℝ)) := by exact_mod_cast hn
  have hcR : ((noncleanCoreDeletion K Δ k).card : ℝ) ≤
      (ownedCoreDeletion K (nearBadGood G K.C S)).card +
        (ownedCoreDeletion K (candidateEndpoints E Prod.fst Prod.snd)).card := by exact_mod_cast hc
  have he := eligible_good_deletion_sixth_power K Δ k hlarge
  change ((ownedCoreDeletion K (candidateEndpoints E Prod.fst Prod.snd)).card : ℝ) ≤ _ at he
  linarith

theorem retained_good_core_clean {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) {u : V}
    (hu : u ∈ goodCores K Δ k) (hkeep : u ∉ noncleanCoreDeletion K Δ k) :
    CleanCoreAt G K.C (goodCores K Δ k) ⟨u, ((mem_goodCores K Δ k u).mp hu).1⟩ := by
  classical
  by_contra hn
  apply hkeep
  apply mem_union_left
  apply mem_filter.mpr
  refine ⟨hu, ?_⟩
  rintro ⟨huC, hc⟩
  exact hn hc

end DirectionA
