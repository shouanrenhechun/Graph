import DirectionA.OutsideEdges

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An intrinsic finite-set description of an optimal corona decomposition:
the core is a disjoint union of complete components, each local parameter
is optimal and saturated, and the external vertices are independent.
Saturation forces each external vertex to be a private leaf. -/
def OptimalCoronaCore {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ) : Prop :=
  TwinEdges G K.C ∧
    (∀ v ∈ K.C, (K.part v).card ∈ optimalParameters Δ k ∧
      degreeIn G K.C v + (K.part v).card = Δ) ∧
    ∀ x ∈ K.Q, ∀ y ∈ K.Q, ¬ G.Adj x y

theorem equality_has_optimal_corona_core {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ) (heq : deficit G Δ k = 0) :
    OptimalCoronaCore K Δ k :=
  ⟨fun u hu v hv h => (equality_core_edge_rigidity K Δ k hlarge hΔ heq u hu v hv h).1,
    equality_optimal_saturated K Δ k hlarge hΔ heq,
    equality_external_independent K Δ k hlarge hΔ heq⟩

theorem saturated_unique_neighbor {G : SimpleGraph V} (K : Allocation G) (Δ : ℕ)
    (hΔ : MaxDegreeLE G Δ) (hs : ∀ v ∈ K.C, degreeIn G K.C v + (K.part v).card = Δ)
    {c q u : V} (hc : c ∈ K.C) (hq : q ∈ K.part c) (hu : u ∈ K.C)
    (hadj : G.Adj u q) : u = c := by
  classical
  have hmem : q ∈ neighbors G univ u := mem_filter.mpr ⟨mem_univ _, hadj⟩
  rw [saturated_neighbors K Δ hΔ hu (hs u hu)] at hmem
  have hqQ := K.part_subset c hc hq
  rcases mem_union.mp hmem with hc' | hp
  · exact (disjoint_left.mp K.disjoint (mem_filter.mp hc').1 hqQ).elim
  · by_contra hne
    exact disjoint_left.mp (K.part_disjoint u hu c hc hne) hp hq

/-- Positive weighted selection upper bound on a clique-partition core.
Combined with the general selection lower bound it gives the converse
direction of the equality-rigidity lemma for these cores. -/
theorem clique_core_weight_bound (G : SimpleGraph V) (C : Finset V) (k : ℕ)
    (w : V → ℝ) (ht : TwinEdges G C) (hw : ∀ u ∈ C, 0 ≤ w u)
    (hmin : ∀ u ∈ C, k ≤ degreeIn G C u)
    (hconst : ∀ u ∈ C, ∀ x ∈ closedWithin G C u, w x = w u)
    {F : Finset V} (hFC : F ⊆ C) (hF : CliqueBound G k F) :
    (∑ v ∈ F, w v) ≤ ∑ v ∈ C, w v * selectionProbability k (degreeIn G C v) := by
  classical
  let blocks := coreBlocks G C
  have hcover : blocks.biUnion (fun S => F ∩ S) = F := by
    ext x
    constructor
    · intro hx
      obtain ⟨S, _, hx⟩ := mem_biUnion.mp hx
      exact (mem_inter.mp hx).1
    · intro hx
      exact mem_biUnion.mpr ⟨closedWithin G C x, mem_image.mpr ⟨x, hFC hx, rfl⟩,
        mem_inter.mpr ⟨hx, mem_insert_self _ _⟩⟩
  have hdisj : ∀ S ∈ blocks, ∀ T ∈ blocks, S ≠ T → Disjoint (F ∩ S) (F ∩ T) := by
    intro S hS T hT hne
    exact (coreBlocks_disjoint ht S hS T hT hne).mono inter_subset_right inter_subset_right
  rw [← hcover, sum_biUnion hdisj]
  have hpartition : (∑ v ∈ C, w v * selectionProbability k (degreeIn G C v)) =
      ∑ S ∈ blocks, ∑ v ∈ S, w v * selectionProbability k (degreeIn G C v) := by
    calc
      _ = ∑ v ∈ (coreBlocks G C).biUnion id, w v * selectionProbability k (degreeIn G C v) := by
        rw [coreBlocks_cover]
      _ = _ := sum_biUnion (coreBlocks_disjoint ht)
  rw [hpartition]
  apply sum_le_sum
  intro S hS
  obtain ⟨u, hu, rfl⟩ := (mem_coreBlocks G C S).mp hS
  have hc : (F ∩ closedWithin G C u).card ≤ k + 1 :=
    hF _ inter_subset_left (by
      intro x hx y hy hxy
      exact block_clique ht hu x (mem_inter.mp hx).2 y (mem_inter.mp hy).2 hxy)
  have hsumF : (∑ x ∈ F ∩ closedWithin G C u, w x) =
      ((F ∩ closedWithin G C u).card : ℝ) * w u := by
    calc
      _ = ∑ _x ∈ F ∩ closedWithin G C u, w u := by
        apply sum_congr rfl
        intro x hx
        exact hconst u hu x (mem_inter.mp hx).2
      _ = _ := by simp
  have hsumC : (∑ x ∈ closedWithin G C u, w x * selectionProbability k (degreeIn G C x)) =
      ((k : ℝ) + 1) * w u := by
    have hpoint : ∀ x ∈ closedWithin G C u,
        w x * selectionProbability k (degreeIn G C x) = w u * selectionProbability k (degreeIn G C u) := by
      intro x hx
      have he := congrArg Finset.card (block_member_same ht hu hx).2
      rw [card_closedWithin, card_closedWithin] at he
      have hd : degreeIn G C x = degreeIn G C u := by omega
      rw [hd, hconst u hu x hx]
    rw [sum_congr rfl hpoint]
    simp only [sum_const, nsmul_eq_mul, card_closedWithin, Nat.cast_add, Nat.cast_one]
    rw [probability_large k _ (hmin u hu)]
    have hd : (degreeIn G C u : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [hsumF, hsumC]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (hw u hu)

theorem corona_core_mean {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hcore : OptimalCoronaCore K Δ k) :
    allocationBeta K k = allocationMean K k := by
  have hw : ∀ u ∈ K.C, 0 ≤ (K.part u).card - (1 : ℝ) := by
    intro u hu
    have hc : (1 : ℝ) ≤ (K.part u).card := by exact_mod_cast card_pos.mpr (K.part_nonempty u hu)
    linarith
  have hmin : ∀ u ∈ K.C, k ≤ degreeIn G K.C u := by
    intro u hu
    have ha := (optimal_parameter_bounds Δ k _ hlarge (hcore.2.1 u hu).1).2
    have hh := (hcore.2.1 u hu).2
    omega
  have hconst : ∀ u ∈ K.C, ∀ x ∈ closedWithin G K.C u,
      (K.part x).card - (1 : ℝ) = (K.part u).card - (1 : ℝ) := by
    intro u hu x hx
    have hh := block_member_same hcore.1 hu hx
    have he := congrArg Finset.card hh.2
    rw [card_closedWithin, card_closedWithin] at he
    have hsx := (hcore.2.1 x hh.1).2
    have hsu := (hcore.2.1 u hu).2
    have ha : (K.part x).card = (K.part u).card := by omega
    rw [ha]
  obtain ⟨F, hFC, hF, hweight⟩ := beta_attained K.C (DegenerateOn G k) (degenerate_empty G k)
    (fun v => (K.part v).card - (1 : ℝ))
  have hle := clique_core_weight_bound G K.C k _ hcore.1 hw hmin hconst hFC (degenerate_cliqueBound hF)
  change _ ≤ allocationMean K k at hle
  change (∑ v ∈ F, ((K.part v).card - (1 : ℝ))) = allocationBeta K k at hweight
  rw [hweight] at hle
  have hge := selectionGap_nonneg K k
  unfold selectionGap at hge
  linarith

/-- Complete positive-weight selection equality criterion (A2.3.3), in
the equivalent true-twin / component-constant formulation. -/
theorem positive_selection_equality_iff (G : SimpleGraph V) (C : Finset V)
    (k : ℕ) (w : V → ℝ) (hw : ∀ u ∈ C, 0 < w u)
    (hmin : ∀ u ∈ C, k + 1 ≤ degreeIn G C u) :
    (beta C (DegenerateOn G k) (degenerate_empty G k) w =
      ∑ v ∈ C, w v * selectionProbability k (degreeIn G C v)) ↔
    (TwinEdges G C ∧ ∀ u ∈ C, ∀ v ∈ C, G.Adj u v → w u = w v) := by
  classical
  constructor
  · intro heq
    have hh := positive_selection_edge_rigidity G C k w hw hmin heq
    exact ⟨fun u hu v hv h => (hh u hu v hv h).1,
      fun u hu v hv h => (hh u hu v hv h).2⟩
  · rintro ⟨ht, he⟩
    have hconst : ∀ u ∈ C, ∀ x ∈ closedWithin G C u, w x = w u := by
      intro u hu x hx
      rcases mem_insert.mp hx with rfl | hx
      · rfl
      · exact (he u hu x (mem_filter.mp hx).1 (mem_filter.mp hx).2).symm
    obtain ⟨F, hFC, hF, hweight⟩ := beta_attained C (DegenerateOn G k) (degenerate_empty G k) w
    have hl := clique_core_weight_bound G C k w ht (fun u hu => (hw u hu).le)
      (fun u hu => by have hh := hmin u hu; omega) hconst hFC (degenerate_cliqueBound hF)
    rw [hweight] at hl
    obtain ⟨B, hBC, hB, hb⟩ := weighted_degenerate G C k w
    have hmem : B ∈ feasibleSelections C (DegenerateOn G k) := by
      simp only [feasibleSelections, mem_filter, mem_powerset]
      exact ⟨hBC, hB⟩
    have hβ : (∑ v ∈ B, w v) ≤ beta C (DegenerateOn G k) (degenerate_empty G k) w :=
      Finset.le_sup' (fun F : Finset V => ∑ v ∈ F, w v) hmem
    exact le_antisymm hl (hb.trans hβ)

theorem clique_bound_cluster_degenerate {G : SimpleGraph V} {C F : Finset V} {k : ℕ}
    (ht : TwinEdges G C) (hFC : F ⊆ C) (hcl : CliqueBound G k F) : DegenerateOn G k F := by
  classical
  intro U hUF hUne
  obtain ⟨v, hv⟩ := hUne
  have hvF := hUF hv
  have hvC := hFC hvF
  let T := F ∩ closedWithin G C v
  have hvT : v ∈ T := mem_inter.mpr ⟨hvF, mem_insert_self _ _⟩
  have hcard : T.card ≤ k + 1 := hcl T inter_subset_left (by
    intro x hx y hy hxy
    exact block_clique ht hvC x (mem_inter.mp hx).2 y (mem_inter.mp hy).2 hxy)
  have hsub : neighbors G U v ⊆ T.erase v := by
    intro x hx
    obtain ⟨hxU, hvx⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨Ne.symm hvx.ne,
      mem_inter.mpr ⟨hUF hxU, mem_insert_of_mem (mem_filter.mpr ⟨hFC (hUF hxU), hvx⟩)⟩⟩
  refine ⟨v, hv, ?_⟩
  have hh := card_le_card hsub
  rw [card_erase_of_mem hvT] at hh
  change (neighbors G U v).card ≤ k
  omega

theorem corona_core_lower {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ) (hcore : OptimalCoronaCore K Δ k)
    {D : Finset V} (hdom : Dominates G D) (hcl : CliqueBound G k D) :
    constant Δ k * Fintype.card V ≤ (D.card : ℝ) := by
  classical
  let F := D ∩ K.C
  have hFC : F ⊆ K.C := inter_subset_right
  have hFD : F ⊆ D := inter_subset_left
  let B := (K.C \ F).biUnion K.part
  have hBD : B ⊆ D := by
    intro q hq
    obtain ⟨c, hc, hqc⟩ := mem_biUnion.mp hq
    obtain ⟨hcC, hcF⟩ := mem_sdiff.mp hc
    have hcD : c ∉ D := fun hcD => hcF (mem_inter.mpr ⟨hcD, hcC⟩)
    have hqQ := K.part_subset c hcC hqc
    by_contra hqD
    obtain ⟨u, huD, huq⟩ := hdom q hqD
    have huCQ : u ∈ K.C ∪ K.Q := by rw [K.union_eq]; exact mem_univ _
    rcases mem_union.mp huCQ with huC | huQ
    · have he := saturated_unique_neighbor K Δ hΔ (fun v hv => (hcore.2.1 v hv).2) hcC hqc huC huq
      exact hcD (he ▸ huD)
    · exact hcore.2.2 u huQ q hqQ huq
  have hBQ : B ⊆ K.Q := by
    intro q hq
    obtain ⟨c, hc, hqc⟩ := mem_biUnion.mp hq
    exact K.part_subset c (mem_sdiff.mp hc).1 hqc
  have hd : Disjoint F B := K.disjoint.mono hFC hBQ
  have hcount : F.card + (∑ c ∈ K.C \ F, (K.part c).card) ≤ D.card := by
    have hh := card_le_card (union_subset hFD hBD)
    rw [card_union_of_disjoint hd, card_biUnion (by
      intro a ha b hb hab
      exact K.part_disjoint a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1 hab)] at hh
    exact hh
  have hsum := sum_sdiff hFC (f := fun c => (K.part c).card)
  rw [K.sum_parts] at hsum
  have hn : K.Q.card + F.card ≤ D.card + ∑ c ∈ F, (K.part c).card := by omega
  have hr : (K.Q.card : ℝ) + F.card ≤ (D.card : ℝ) + ∑ c ∈ F, ((K.part c).card : ℝ) := by
    exact_mod_cast hn
  have hwF : (∑ c ∈ F, ((K.part c).card - (1 : ℝ))) ≤ allocationBeta K k := by
    have hmem : F ∈ feasibleSelections K.C (DegenerateOn G k) := by
      simp only [feasibleSelections, mem_filter, mem_powerset]
      refine ⟨hFC, ?_⟩
      exact clique_bound_cluster_degenerate hcore.1 hFC
        (fun T hTF hTcl => hcl T (hTF.trans hFD) hTcl)
    exact Finset.le_sup' (fun F : Finset V => ∑ v ∈ F, ((K.part v).card - (1 : ℝ))) hmem
  have hL : (∑ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v)) = 0 := by
    apply sum_eq_zero
    intro v hv
    have hs := (hcore.2.1 v hv).2
    exact (localLoss_eq_zero_iff Δ k _ _ hlarge (card_pos.mpr (K.part_nonempty v hv))
      (by omega : degreeIn G K.C v + (K.part v).card ≤ Δ)).mpr (hcore.2.1 v hv)
  rw [allocation_loss_identity] at hL
  have hmean := corona_core_mean K Δ k hlarge hcore
  rw [hmean] at hwF
  rw [sum_sub_distrib] at hwF
  simp only [sum_const, nsmul_eq_mul, mul_one] at hwF
  linarith

/-- Paper A2.5.1 in an intrinsic corona-decomposition formulation.
All conditions are explicit adjacency/partition conditions, with no
domination-number equality hidden in the structural predicate. -/
theorem equality_iff_optimal_corona_core (G : SimpleGraph V) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hno : NoIsolates G) (hΔ : MaxDegreeLE G Δ) :
    deficit G Δ k = 0 ↔ ∃ K : Allocation G, OptimalCoronaCore K Δ k := by
  constructor
  · intro heq
    obtain ⟨K⟩ := exists_allocation G hno
    exact ⟨K, equality_has_optimal_corona_core K Δ k hlarge hΔ heq⟩
  · rintro ⟨K, hcore⟩
    obtain ⟨D, hD, hdeg, hc⟩ := gamma_spec G (DegenerateOn G k) (exists_degenerate_dominating G k)
    have hl := corona_core_lower K Δ k hlarge hΔ hcore hD (degenerate_cliqueBound hdeg)
    change D.card = gammaK G k at hc
    rw [hc] at hl
    have hn := deficit_nonneg Δ k hno hΔ
    unfold deficit at *
    linarith

theorem sandwich_equality_iff_corona_core (G : SimpleGraph V) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hno : NoIsolates G) (hΔ : MaxDegreeLE G Δ)
    (P : Finset V → Prop) (hL : ∀ D, DegenerateOn G k D → P D)
    (hU : ∀ D, P D → CliqueBound G k D)
    (hf : ∃ D, Dominates G D ∧ P D) :
    (gamma G P hf : ℝ) = constant Δ k * Fintype.card V ↔
      ∃ K : Allocation G, OptimalCoronaCore K Δ k := by
  constructor
  · intro heq
    obtain ⟨D, hD, hdeg, hc⟩ := gamma_spec G (DegenerateOn G k) (exists_degenerate_dominating G k)
    have hp := gamma_le G P hf hD (hL D hdeg)
    change D.card = gammaK G k at hc
    rw [hc] at hp
    have hpr : (gamma G P hf : ℝ) ≤ gammaK G k := by exact_mod_cast hp
    have hn := deficit_nonneg Δ k hno hΔ
    have hz : deficit G Δ k = 0 := by unfold deficit at *; linarith
    exact (equality_iff_optimal_corona_core G Δ k hlarge hno hΔ).mp hz
  · rintro ⟨K, hcore⟩
    obtain ⟨D, hD, hPD, hc⟩ := gamma_spec G P hf
    have hl := corona_core_lower K Δ k hlarge hΔ hcore hD (hU D hPD)
    rw [hc] at hl
    obtain ⟨B, hB, hdeg, hb⟩ := degenerate_upper_bound G Δ k hno hΔ
    have hu : (gamma G P hf : ℝ) ≤ B.card := by exact_mod_cast gamma_le G P hf hB (hL B hdeg)
    exact le_antisymm (hu.trans hb) hl

end DirectionA
