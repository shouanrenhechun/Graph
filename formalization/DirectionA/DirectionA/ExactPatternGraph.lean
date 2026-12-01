import DirectionA.ExactGainMinimum

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def sharedNeighborCount (G : SimpleGraph V) (C : Finset V) (u v : V) : ℕ :=
  (((neighbors G C u).erase v) ∩ ((neighbors G C v).erase u)).card

theorem swapBlock_card_private_union (G : SimpleGraph V) (C : Finset V) {u v : V} (hAdj : G.Adj u v) :
    (swapBlock G C u v).card = (((neighbors G C u).erase v) ∪ ((neighbors G C v).erase u)).card + 2 := by
  classical
  let D := (neighbors G C u).erase v
  let E := (neighbors G C v).erase u
  have hX : swapBlock G C u v = insert u (insert v (D ∪ E)) := by
    ext x
    simp only [swapBlock, D, E, mem_insert, mem_union, mem_erase]
    tauto
  have huD : u ∉ D := by intro h; exact (mem_filter.mp (mem_of_mem_erase h)).2.ne rfl
  have hvE : v ∉ E := by intro h; exact (mem_filter.mp (mem_of_mem_erase h)).2.ne rfl
  have hu : u ∉ insert v (D ∪ E) := by simp [hAdj.ne, huD, E]
  have hv : v ∉ D ∪ E := by simp [D, hvE]
  rw [hX, card_insert_of_notMem hu, card_insert_of_notMem hv]

theorem graph_gain_eq_jointPattern (G : SimpleGraph V) (C : Finset V) (k : ℕ) (w : V → ℝ)
    {u v : V} (huC : u ∈ C) (hvC : v ∈ C) (hAdj : G.Adj u v)
    (hwu : 0 ≤ w u) (hwv : 0 ≤ w v) (hku : k < degreeIn G C u) (hkv : k < degreeIn G C v) :
    graphPrefixIntegral G C k w u v / ((swapBlock G C u v).card : ℝ) =
      jointPatternGain (sharedNeighborCount G C u v)
        (((neighbors G C u).erase v) \ ((neighbors G C v).erase u)).card
        (((neighbors G C v).erase u) \ ((neighbors G C u).erase v)).card k (w u) (w v) := by
  classical
  let D := (neighbors G C u).erase v
  let E := (neighbors G C v).erase u
  let c := (D ∩ E).card
  let p := (D \ E).card
  let q := (E \ D).card
  have hD : D.card + 1 = degreeIn G C u := card_erase_add_one (mem_filter.mpr ⟨hvC, hAdj⟩)
  have hE : E.card + 1 = degreeIn G C v := card_erase_add_one (mem_filter.mpr ⟨huC, hAdj.symm⟩)
  have hp : p + c = D.card := card_sdiff_add_card_inter D E
  have hq : q + c = E.card := by
    have hh := card_sdiff_add_card_inter E D
    rwa [inter_comm E D] at hh
  have hr : (swapBlock G C u v).card = c + p + q + 2 := by
    have hh := card_union_add_card_inter D E
    have hx := swapBlock_card_private_union G C hAdj
    change _ = (D ∪ E).card + 2 at hx
    omega
  have hDR : ((c + p : ℕ) : ℝ) + 1 = (degreeIn G C u : ℝ) := by
    exact_mod_cast (by omega : c + p + 1 = degreeIn G C u)
  have hER : ((c + q : ℕ) : ℝ) + 1 = (degreeIn G C v : ℝ) := by
    exact_mod_cast (by omega : c + q + 1 = degreeIn G C v)
  have hrR : ((c + p + q : ℕ) : ℝ) + 2 = ((swapBlock G C u v).card : ℝ) := by exact_mod_cast hr.symm
  change _ = jointPatternGain c p q k (w u) (w v)
  rw [jointPatternGain, hDR, hER, hrR, graph_prefix_integral_exact G C k w huC hvC hAdj hwu hwv hku hkv]

theorem good_edge_exact_pattern {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) {u v : V} (hu : u ∈ goodCores K Δ k) (hv : v ∈ goodCores K Δ k)
    (hAdj : G.Adj u v) (hne : closedWithin G K.C u ≠ closedWithin G K.C v) :
    ((K.part u).card, (K.part v).card, sharedNeighborCount G K.C u v) ∈ exactGainPatterns Δ k := by
  classical
  have hgu := (mem_goodCores K Δ k u).mp hu
  have hgv := (mem_goodCores K Δ k v).mp hv
  let D := (neighbors G K.C u).erase v
  let E := (neighbors G K.C v).erase u
  let c := (D ∩ E).card
  have hD : D.card + 1 = degreeIn G K.C u := card_erase_add_one (mem_filter.mpr ⟨hgv.1, hAdj⟩)
  have hE : E.card + 1 = degreeIn G K.C v := card_erase_add_one (mem_filter.mpr ⟨hgu.1, hAdj.symm⟩)
  have hcD : c ≤ D.card := card_le_card inter_subset_left
  have hcE : c ≤ E.card := card_le_card inter_subset_right
  have hneDE : D ≠ E := by
    intro he
    apply hne
    have hvN : v ∈ neighbors G K.C u := mem_filter.mpr ⟨hgv.1, hAdj⟩
    have huN : u ∈ neighbors G K.C v := mem_filter.mpr ⟨hgu.1, hAdj.symm⟩
    unfold closedWithin
    rw [← insert_erase hvN, ← insert_erase huN]
    change insert u (insert v D) = insert v (insert u E)
    rw [he, insert_comm]
  have hstrict : c < D.card ∨ c < E.card := by
    by_contra hn
    push Not at hn
    have h₁ : D ∩ E = D := eq_of_subset_of_card_le inter_subset_left hn.1
    have h₂ : D ∩ E = E := eq_of_subset_of_card_le inter_subset_right hn.2
    exact hneDE (h₁.symm.trans h₂)
  apply (mem_exactGainPatterns Δ k _ _ _).mpr
  change _ ∧ _ ∧ c ≤ Δ - (K.part u).card - 1 ∧ c ≤ Δ - (K.part v).card - 1 ∧
    (c < Δ - (K.part u).card - 1 ∨ c < Δ - (K.part v).card - 1)
  refine ⟨hgu.2.1, hgv.2.1, ?_, ?_, ?_⟩ <;> omega

theorem good_edge_gain_eq_exactPattern {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) {u v : V} (hu : u ∈ goodCores K Δ k) (hv : v ∈ goodCores K Δ k)
    (hAdj : G.Adj u v) :
    graphPrefixIntegral G K.C k (fun x => (K.part x).card - (1 : ℝ)) u v /
        ((swapBlock G K.C u v).card : ℝ) =
      exactPatternGain Δ k (K.part u).card (K.part v).card (sharedNeighborCount G K.C u v) := by
  classical
  have hgu := (mem_goodCores K Δ k u).mp hu
  have hgv := (mem_goodCores K Δ k v).mp hv
  have hdu := good_core_data K Δ k hlarge hu
  have hdv := good_core_data K Δ k hlarge hv
  have hw := (good_uniform_parameter_bounds Δ k hlarge).2.2.1
  rw [graph_gain_eq_jointPattern G K.C k (fun x => (K.part x).card - (1 : ℝ)) hgu.1 hgv.1 hAdj
    (hw.le.trans hdu.2.2.1) (hw.le.trans hdv.2.2.1) (by omega) (by omega)]
  let D := (neighbors G K.C u).erase v
  let E := (neighbors G K.C v).erase u
  have hD : D.card + 1 = degreeIn G K.C u := card_erase_add_one (mem_filter.mpr ⟨hgv.1, hAdj⟩)
  have hE : E.card + 1 = degreeIn G K.C v := card_erase_add_one (mem_filter.mpr ⟨hgu.1, hAdj.symm⟩)
  have hp := card_sdiff_add_card_inter D E
  have hq := card_sdiff_add_card_inter E D
  rw [inter_comm E D] at hq
  have heD : (D \ E).card = Δ - (K.part u).card - 1 - sharedNeighborCount G K.C u v := by
    change _ = Δ - (K.part u).card - 1 - (D ∩ E).card
    omega
  have heE : (E \ D).card = Δ - (K.part v).card - 1 - sharedNeighborCount G K.C u v := by
    change _ = Δ - (K.part v).card - 1 - (D ∩ E).card
    omega
  change jointPatternGain _ (D \ E).card (E \ D).card _ _ _ = _
  rw [heD, heE]
  rfl

theorem good_edge_minimumExactGain {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) {u v : V} (hu : u ∈ goodCores K Δ k) (hv : v ∈ goodCores K Δ k)
    (hAdj : G.Adj u v) (hne : closedWithin G K.C u ≠ closedWithin G K.C v) :
    minimumExactGain Δ k hlarge ≤
      graphPrefixIntegral G K.C k (fun x => (K.part x).card - (1 : ℝ)) u v /
        ((swapBlock G K.C u v).card : ℝ) := by
  rw [good_edge_gain_eq_exactPattern K Δ k hlarge hu hv hAdj]
  exact minimumExactGain_le Δ k _ _ _ hlarge (good_edge_exact_pattern K Δ k hlarge hu hv hAdj hne)

end DirectionA
