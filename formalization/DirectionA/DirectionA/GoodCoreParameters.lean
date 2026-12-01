import DirectionA.NearBadCounting

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def goodCores {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) : Finset V :=
  K.C \ badCores K Δ k

theorem mem_goodCores {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) (u : V) :
    u ∈ goodCores K Δ k ↔ u ∈ K.C ∧ (K.part u).card ∈ optimalParameters Δ k ∧
      degreeIn G K.C u + (K.part u).card = Δ := by
  classical
  simp [goodCores, badCores, and_assoc] <;> tauto

theorem bad_complement_good {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) :
    K.C \ goodCores K Δ k = badCores K Δ k := by
  classical
  ext u
  have hsub : badCores K Δ k ⊆ K.C := filter_subset _ _
  simp only [goodCores, mem_sdiff]
  constructor
  · rintro ⟨huC, hh⟩
    by_contra huB
    exact hh ⟨huC, huB⟩
  · intro huB
    exact ⟨hsub huB, fun hh => hh.2 huB⟩

noncomputable def goodDegreeBound (Δ k : ℕ) : ℕ := Δ - optimalParameter Δ k
noncomputable def goodWeightFloor (Δ k : ℕ) : ℝ := (optimalParameter Δ k : ℝ) - 1
noncomputable def goodSizeCap (Δ k : ℕ) : ℕ := (optimalParameters Δ k).sup fun a => a + 1

theorem minimum_optimal_parameter (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) :
    optimalParameter Δ k ∈ optimalParameters Δ k :=
  (all_optimal_parameters Δ k _ hlarge).mpr (Or.inl rfl)

theorem goodSizeCap_le_successor (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) :
    goodSizeCap Δ k ≤ optimalParameter Δ k + 2 := by
  apply Finset.sup_le_iff.mpr
  intro a ha
  rcases (all_optimal_parameters Δ k a hlarge).mp ha with h | ⟨h, _⟩ <;> omega

theorem optimal_size_le_goodSizeCap (Δ k a : ℕ) (ha : a ∈ optimalParameters Δ k) :
    a + 1 ≤ goodSizeCap Δ k := Finset.le_sup (f := fun a => a + 1) ha

theorem goodSizeCap_eq_max_add_one (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) :
    goodSizeCap Δ k = (optimalParameters Δ k).max' (optimalParameters_nonempty Δ k hlarge) + 1 := by
  classical
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro a ha
    exact Nat.add_le_add_right (Finset.le_max' _ _ ha) 1
  · exact optimal_size_le_goodSizeCap Δ k _ (Finset.max'_mem _ _)

theorem good_uniform_parameter_bounds (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) :
    2 ≤ goodDegreeBound Δ k ∧ goodDegreeBound Δ k ≤ Δ ∧
      0 < goodWeightFloor Δ k ∧ (goodSizeCap Δ k : ℝ) ≤ 4 * goodWeightFloor Δ k := by
  have hh := optimal_parameter_bounds Δ k _ hlarge (minimum_optimal_parameter Δ k hlarge)
  have ha : (2 : ℝ) ≤ optimalParameter Δ k := by exact_mod_cast hh.1
  have hcap : (goodSizeCap Δ k : ℝ) ≤ (optimalParameter Δ k : ℝ) + 2 := by
    exact_mod_cast goodSizeCap_le_successor Δ k hlarge
  dsimp [goodDegreeBound, goodWeightFloor]
  refine ⟨by omega, Nat.sub_le _ _, by linarith, ?_⟩
  linarith

theorem good_core_data {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) {u : V} (hu : u ∈ goodCores K Δ k) :
    2 * k + 2 ≤ degreeIn G K.C u ∧ degreeIn G K.C u ≤ goodDegreeBound Δ k ∧
      goodWeightFloor Δ k ≤ (K.part u).card - (1 : ℝ) ∧ (K.part u).card + 1 ≤ goodSizeCap Δ k := by
  have hg := (mem_goodCores K Δ k u).mp hu
  have ha := optimal_parameter_bounds Δ k _ hlarge hg.2.1
  have hop := (all_optimal_parameters Δ k _ hlarge).mp hg.2.1
  have hlow : optimalParameter Δ k ≤ (K.part u).card := by rcases hop with h | ⟨h, _⟩ <;> omega
  have hcap := optimal_size_le_goodSizeCap Δ k _ hg.2.1
  have hlowR : (optimalParameter Δ k : ℝ) ≤ (K.part u).card := by exact_mod_cast hlow
  dsimp [goodDegreeBound, goodWeightFloor]
  exact ⟨by omega, by omega, by linarith, by omega⟩

theorem degreeIn_subset (G : SimpleGraph V) (C S : Finset V) (hS : S ⊆ C) (u : V) :
    degreeIn G S u ≤ degreeIn G C u := by
  classical
  apply card_le_card
  intro x hx
  exact mem_filter.mpr ⟨hS (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩

theorem good_restricted_degree_bound {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) :
    ∀ u ∈ goodCores K Δ k, degreeIn G (goodCores K Δ k) u ≤ goodDegreeBound Δ k := by
  intro u hu
  exact (degreeIn_subset G K.C _ sdiff_subset u).trans (good_core_data K Δ k hlarge hu).2.1

theorem eligible_endpoints_good (G : SimpleGraph V) (C S : Finset V) :
    candidateEndpoints (eligibleDefectEdges G C S) Prod.fst Prod.snd ⊆ S := by
  classical
  intro x hx
  obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
  have hb := ((mem_eligibleDefectEdges G C S e).mp he).2.2.2.2
  simp only [mem_insert, mem_singleton] at hxe
  rcases hxe with h | h
  · subst x; exact hb (mem_insert_self _ _)
  · subst x; exact hb (mem_insert_of_mem (mem_insert_self _ _))

end DirectionA
