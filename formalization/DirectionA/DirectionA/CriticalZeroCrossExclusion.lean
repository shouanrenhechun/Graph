import DirectionA.CriticalZeroGeneralReplacement
import DirectionA.CriticalUncoveredEvents

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def criticalCleanCores {G : SimpleGraph V} (K : Allocation G) (k : ℕ) : Finset V :=
  (criticalSampleBlocks K k).biUnion id

theorem critical_clean_cores_good {G : SimpleGraph V} (K : Allocation G) (k : ℕ) :
    criticalCleanCores K k ⊆ criticalGoodCores K k := by
  intro c hc
  obtain ⟨B,hB,hcB⟩ := mem_biUnion.mp hc
  exact criticalSampleBlocks_good K k ⟨B,hB⟩ hcB

/-- Keep half of each clean clique while skipping the designated owners.
Each clique receives an independent prescription. -/
theorem critical_clean_half_avoiding {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (F : Finset V) (hF : ∀ B ∈ criticalSampleBlocks K k, (B ∩ F).card ≤ k+1) :
    ∃ A : Finset V, A ⊆ criticalCleanCores K k ∧ Disjoint A F ∧ DegenerateOn G k A ∧
      (∀ c ∈ criticalCleanCores K k, c ∉ A → ∃ a ∈ A, G.Adj a c) ∧
      2*A.card = (criticalCleanCores K k).card := by
  have hex (B : criticalSampleBlocks K k) : ∃ T ⊆ B.val \ F, T.card = k+1 := by
    apply exists_subset_card_eq
    have h := card_sdiff_add_card_inter B.val F
    have hb := criticalSampleBlocks_card K k B
    have hf := hF B.val B.property
    omega
  let ω : CriticalCoreSamples K k := fun B => ⟨Classical.choose (hex B), mem_powersetCard.mpr
    ⟨(Classical.choose_spec (hex B)).1.trans sdiff_subset,(Classical.choose_spec (hex B)).2⟩⟩
  let P := criticalCleanCores K k
  let A := criticalSampledSelection K k ω ∩ P
  have hAB (B : Finset V) (hB : B ∈ criticalSampleBlocks K k) : A ∩ B = (ω ⟨B,hB⟩).val := by
    rw [← criticalSampledSelection_inter]
    ext x
    have hBP : x ∈ B → x ∈ P := fun hx => mem_biUnion.mpr ⟨B,hB,hx⟩
    simp only [A,mem_inter]
    tauto
  have hdeg := (criticalSampledSelection_optimal K k ω).2.1
  refine ⟨A,inter_subset_right,disjoint_left.mpr ?_,degenerate_mono hdeg inter_subset_left,?_,?_⟩
  · intro x hx hxF
    obtain ⟨B,hB,hxB⟩ := mem_biUnion.mp (mem_inter.mp hx).2
    have hm := (hAB B hB) ▸ mem_inter.mpr ⟨hx,hxB⟩
    exact (mem_sdiff.mp ((Classical.choose_spec (hex ⟨B,hB⟩)).1 hm)).2 hxF
  · intro c hc hn
    obtain ⟨B,hB,hcB⟩ := mem_biUnion.mp hc
    obtain ⟨r,hr,he⟩ := (mem_criticalSampleBlocks K k B).mp hB
    have hp : 0 < (A ∩ B).card := by rw [hAB B hB,(mem_powersetCard.mp (ω ⟨B,hB⟩).property).2]; omega
    obtain ⟨a,ha⟩ := card_pos.mp hp
    obtain ⟨haA,haB⟩ := mem_inter.mp ha
    exact ⟨a,haA,critical_sample_block_clique K k hr a (he.symm ▸ haB) c (he.symm ▸ hcB)
      (fun h => hn (h ▸ haA))⟩
  · let B := criticalSampleBlocks K k
    have hp := criticalSampleBlocks_pairwise K k
    have he : B.biUnion (fun b => A ∩ b) = A := by
      ext x
      constructor
      · intro h
        obtain ⟨b,_,hx⟩ := mem_biUnion.mp h
        exact (mem_inter.mp hx).1
      · intro hx
        obtain ⟨b,hb,hxb⟩ := mem_biUnion.mp (mem_inter.mp hx).2
        exact mem_biUnion.mpr ⟨b,hb,mem_inter.mpr ⟨hx,hxb⟩⟩
    have ha : A.card = ∑ b ∈ B, (A ∩ b).card := by
      conv_lhs => rw [← he]
      exact card_biUnion (fun b hb d hd hbd => (hp b hb d hd hbd).mono inter_subset_right inter_subset_right)
    change 2*A.card = (B.biUnion id).card
    rw [ha,card_biUnion hp,mul_sum]
    apply sum_congr rfl
    intro b hb
    rw [hAB b hb,(mem_powersetCard.mp (ω ⟨b,hb⟩).property).2]
    exact (by have hh := criticalSampleBlocks_card K k ⟨b,hb⟩; change b.card = 2*k+2 at hh; dsimp; omega)

theorem critical_clean_cores_mem_iff {G : SimpleGraph V} (K : Allocation G) (k : ℕ) {c : V} :
    c ∈ criticalCleanCores K k ↔ ∃ h : c ∈ K.C, CleanCoreAt G K.C (criticalGoodCores K k) ⟨c,h⟩ := by
  constructor
  · intro hc
    obtain ⟨B,hB,hcB⟩ := mem_biUnion.mp hc
    obtain ⟨d,hd,rfl⟩ := (mem_criticalSampleBlocks K k B).mp hB
    have hcC := closedWithin_subset d.property hcB
    exact ⟨hcC,cleanCoreAt_reachable G K.C _ hd
      ((clean_reachable_iff_closed G K.C _ hd ⟨c,hcC⟩).mpr hcB)⟩
  · rintro ⟨hc,hclean⟩
    exact mem_biUnion.mpr ⟨_,(mem_criticalSampleBlocks K k _).mpr ⟨⟨c,hc⟩,hclean,rfl⟩,
      mem_insert_self _ _⟩

theorem critical_remaining_vertex_iff {G : SimpleGraph V} (K : Allocation G) (k : ℕ) (v : V) :
    v ∉ criticalPurificationDeletion K k ↔
      v ∈ criticalZeroVertices K ∪ ownedCoreDeletion K (criticalCleanCores K k) := by
  let X := criticalPurificationDeletion K k
  let L := criticalPurificationLabels K k
  let P := criticalCleanCores K k
  have hL := critical_purification_labels_subset K k
  have hcore (c : V) (hc : c ∈ K.C) (hn : c ∉ L) : c ∈ criticalZeroCore K ∨ c ∈ P := by
    have hnX : c ∉ X := fun h => hn ((ownedCoreDeletion_core_iff K _ hL hc).mp h)
    rcases critical_retained_core_types K k hc hnX with h1 | ⟨_,hclean⟩
    · exact Or.inl (mem_filter.mpr ⟨hc,h1⟩)
    · exact Or.inr ((critical_clean_cores_mem_iff K k).mpr ⟨hc,hclean⟩)
  constructor
  · intro hn
    have hCQ : v ∈ K.C ∪ K.Q := by rw [K.union_eq]; exact mem_univ _
    rcases mem_union.mp hCQ with hvC | hvQ
    · rcases hcore v hvC (fun h => hn (mem_union_left _ h)) with hz | hp
      · exact mem_union_left _ (mem_union_left _ hz)
      · exact mem_union_right _ (mem_union_left _ hp)
    · obtain ⟨c,hc,hvc⟩ := exists_part_owner K hvQ
      rcases hcore c hc (fun h => hn (mem_union_right _ (mem_biUnion.mpr ⟨c,h,hvc⟩))) with hz | hp
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨c,hz,hvc⟩))
      · exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨c,hp,hvc⟩))
  · intro hv
    rcases mem_union.mp hv with hz | hp
    · exact fun hh => disjoint_left.mp (critical_zero_vertices_preserved K k) hz hh
    · rcases mem_union.mp hp with hc | hq
      · obtain ⟨hcC,hclean⟩ := (critical_clean_cores_mem_iff K k).mp hc
        exact critical_clean_core_not_deleted K k ⟨v,hcC⟩ hclean
      · obtain ⟨c,hc,hvc⟩ := mem_biUnion.mp hq
        obtain ⟨hcC,hclean⟩ := (critical_clean_cores_mem_iff K k).mp hc
        exact fun hh => disjoint_left.mp (critical_clean_block_retained K k ⟨c,hcC⟩ hclean)
          (mem_union_right _ (mem_biUnion.mpr ⟨c,mem_insert_self _ _,hvc⟩)) hh

theorem critical_remaining_order {G : SimpleGraph V} (K : Allocation G) (k : ℕ) :
    Fintype.card {v // v ∉ criticalPurificationDeletion K k} =
      2*(criticalZeroCore K).card + 3*(criticalCleanCores K k).card := by
  let P := criticalCleanCores K k
  let W := criticalZeroVertices K
  let X := criticalPurificationDeletion K k
  have hPC : P ⊆ K.C := (critical_clean_cores_good K k).trans (filter_subset _ _)
  have hn (c : V) (hc : c ∈ P) : c ∉ criticalZeroCore K := by
    intro hz
    have h1 := (mem_filter.mp hz).2
    have h2 := (mem_filter.mp (critical_clean_cores_good K k hc)).2.1
    omega
  have hd : Disjoint W (ownedCoreDeletion K P) := by
    apply disjoint_left.mpr
    intro v hv hp
    rcases mem_union.mp hp with hc | hq
    · exact hn v hc ((ownedCoreDeletion_core_iff K _ (filter_subset _ _) (hPC hc)).mp hv)
    · obtain ⟨c,hc,hvc⟩ := mem_biUnion.mp hq
      exact disjoint_left.mp (retained_part_disjoint_owned K _ (filter_subset _ _) (hPC hc) (hn c hc)) hvc hv
  have he : (univ : Finset V) \ X = W ∪ ownedCoreDeletion K P := by
    ext v
    simpa [X] using critical_remaining_vertex_iff K k v
  have hc : Fintype.card {v // v ∉ X} = ((univ : Finset V) \ X).card := by
    rw [Fintype.card_subtype_compl (fun v => v ∈ X),card_sdiff_of_subset (subset_univ _)]
    simp
  rw [hc,he,card_union_of_disjoint hd,critical_zero_card K]
  change _ + (P ∪ P.biUnion K.part).card = _
  rw [allocation_block_card K P hPC]
  have heq : (∑ c ∈ P, ((K.part c).card+1)) = ∑ _c ∈ P, (3:ℕ) := by
    apply sum_congr rfl
    intro c hc
    rw [(mem_filter.mp (critical_clean_cores_good K k hc)).2.1]
  rw [heq]
  simp [P,Nat.mul_comm]

/-- Transfer a finite dominating certificate on an ambient vertex subset
to the actual induced graph. -/
theorem gammaK_induce_le_of_within (G : SimpleGraph V) (k : ℕ) (W : Set V)
    [Fintype W] (D : Finset V) (hDW : ∀ v ∈ D, v ∈ W) (hdeg : DegenerateOn G k D)
    (hdom : ∀ v ∈ W, v ∉ D → ∃ d ∈ D, G.Adj d v) :
    gammaK (G.induce W) k ≤ D.card := by
  let H := G.induce W
  let T : Finset W := univ.filter fun v => v.val ∈ D
  have him : T.image Subtype.val = D := by
    ext v
    constructor
    · intro hv
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hv
      exact (mem_filter.mp hd).2
    · intro hv
      exact mem_image.mpr ⟨⟨v,hDW v hv⟩,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩
  have hT : DegenerateOn H k T := by
    intro U hUT hne
    have hsubset : U.image Subtype.val ⊆ D := him ▸ image_subset_image hUT
    obtain ⟨v,hv,hvdeg⟩ := hdeg _ hsubset (hne.image Subtype.val)
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    refine ⟨w,hw,?_⟩
    rwa [degreeIn_image H G Subtype.val Subtype.val_injective (fun _ _ => Iff.rfl)] at hvdeg
  have hd : Dominates H T := by
    intro v hv
    obtain ⟨d,hd,hdv⟩ := hdom v.val v.property (fun h => hv (mem_filter.mpr ⟨mem_univ _,h⟩))
    exact ⟨⟨d,hDW d hd⟩,mem_filter.mpr ⟨mem_univ _,hd⟩,hdv⟩
  have h := gamma_le H (DegenerateOn H k) (exists_degenerate_dominating H k) hd hT
  change gammaK H k ≤ D.card
  rwa [← him,card_image_of_injective _ Subtype.val_injective]

/-- Simultaneously selected zero endpoints dominate the designated external
points. Each such point saves one vertex in the actual purification remainder. -/
theorem critical_cross_family_saving {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G (2*k+3))
    (F E Y : Finset V) (hF : ∀ B ∈ criticalSampleBlocks K k, (B ∩ F).card ≤ k+1)
    (hE : E ⊆ (criticalCleanCores K k ∩ F).biUnion K.part)
    (hY : Y ⊆ criticalZeroVertices K) (hind : ∀ y ∈ Y, ∀ z ∈ Y, ¬ G.Adj y z)
    (hedge : ∀ e ∈ E, ∃ y ∈ Y, G.Adj y e) :
    (E.card : ℝ) ≤ halfDeficit (G.induce {v | v ∉ criticalPurificationDeletion K k}) k := by
  let X := criticalPurificationDeletion K k
  let P := criticalCleanCores K k
  let W := criticalZeroVertices K
  have hPC : P ⊆ K.C := (critical_clean_cores_good K k).trans (filter_subset _ _)
  obtain ⟨A,hAP,hAF,hdeg,hdom,hac⟩ := critical_clean_half_avoiding K k F hF
  obtain ⟨I,hYI,hIW,hi,hid,hic⟩ := critical_zero_forced_family K hK.1 Y hY hind
  let J := A ∪ I
  let R := (P \ A).biUnion K.part
  have hER : E ⊆ R := by
    intro e he
    obtain ⟨c,hc,hec⟩ := mem_biUnion.mp (hE he)
    obtain ⟨hcP,hcF⟩ := mem_inter.mp hc
    exact mem_biUnion.mpr ⟨c,mem_sdiff.mpr ⟨hcP,fun hh => disjoint_left.mp hAF hh hcF⟩,hec⟩
  have hJ : DegenerateOn G k J := degenerate_union_independent hdeg hi
    (fun a ha i hii => critical_good_avoids_zero K k hK hMax (critical_clean_cores_good K k (hAP ha)) (hIW hii))
  let T := J ∪ (R \ E)
  obtain ⟨D,hJD,hDT,hd,hdomD⟩ := extend_property (DegenerateOn G k) (degenerate_closed G k) T J
    subset_union_left hJ
  have hDW (v : V) (hv : v ∈ D) : v ∉ X := by
    apply (critical_remaining_vertex_iff K k v).mpr
    rcases mem_union.mp (hDT hv) with hj | hr
    · rcases mem_union.mp hj with ha | hii
      · exact mem_union_right _ (mem_union_left _ (hAP ha))
      · exact mem_union_left _ (hIW hii)
    · obtain ⟨c,hc,hvc⟩ := mem_biUnion.mp (mem_sdiff.mp hr).1
      exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨c,(mem_sdiff.mp hc).1,hvc⟩))
  have hDdom (v : V) (hv : v ∉ X) (hn : v ∉ D) : ∃ d ∈ D, G.Adj d v := by
    rcases mem_union.mp ((critical_remaining_vertex_iff K k v).mp hv) with hw | hp
    · obtain ⟨i,hi,hiv⟩ := hid v hw (fun h => hn (hJD (mem_union_right _ h)))
      exact ⟨i,hJD (mem_union_right _ hi),hiv⟩
    · rcases mem_union.mp hp with hc | hq
      · obtain ⟨a,ha,hav⟩ := hdom v hc (fun h => hn (hJD (mem_union_left _ h)))
        exact ⟨a,hJD (mem_union_left _ ha),hav⟩
      · obtain ⟨c,hc,hvc⟩ := mem_biUnion.mp hq
        by_cases ha : c ∈ A
        · exact ⟨c,hJD (mem_union_left _ ha),K.part_adj c (hPC hc) v hvc⟩
        by_cases he : v ∈ E
        · obtain ⟨y,hy,hyv⟩ := hedge v he
          exact ⟨y,hJD (mem_union_right _ (hYI hy)),hyv⟩
        · have hr : v ∈ R := mem_biUnion.mpr ⟨c,mem_sdiff.mpr ⟨hc,ha⟩,hvc⟩
          exact hdomD v (mem_union_right _ (mem_sdiff.mpr ⟨hr,he⟩)) hn
  have hg := gammaK_induce_le_of_within G k {v | v ∉ X} D hDW hd hDdom
  have hr : R.card = 2*(P \ A).card := by
    change ((P \ A).biUnion K.part).card = _
    rw [card_biUnion (fun c hc d hh hne =>
      K.part_disjoint c (hPC (mem_sdiff.mp hc).1) d (hPC (mem_sdiff.mp hh).1) hne)]
    calc
      _ = ∑ _c ∈ P \ A, (2:ℕ) := sum_congr rfl
        (fun c hc => (mem_filter.mp (critical_clean_cores_good K k (mem_sdiff.mp hc).1)).2.1)
      _ = _ := by simp [Nat.mul_comm]
  have hDC := (card_le_card hDT).trans (card_union_le J (R \ E))
  have hJC := card_union_le A I
  change J.card ≤ _ at hJC
  have he := card_sdiff_add_card_eq_card hER
  have hp := card_sdiff_add_card_eq_card hAP
  have hn := critical_remaining_order K k
  change 2*A.card = P.card at hac
  change (P \ A).card + A.card = P.card at hp
  change Fintype.card {v // v ∉ X} = _ + 3*P.card at hn
  have hbound : 2*gammaK (G.induce {v | v ∉ X}) k + 2*E.card ≤ Fintype.card {v // v ∉ X} := by omega
  have hreal : 2*(gammaK (G.induce {v | v ∉ X}) k:ℝ)+2*E.card ≤
      (Fintype.card {v // v ∉ X}:ℝ) := by exact_mod_cast hbound
  change _ ≤ (Fintype.card {v // v ∉ X}:ℝ)/2-gammaK (G.induce {v | v ∉ X}) k
  linarith

end DirectionA
