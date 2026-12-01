import DirectionA.CriticalZeroCrossExclusion
import DirectionA.CriticalMatchingDeletion

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def criticalCrossBlocks {G : SimpleGraph V} (K : Allocation G) (k : ℕ) :
    Finset (Finset V) :=
  (criticalSampleBlocks K k).filter fun B => ∃ c ∈ B, ∃ x ∈ K.part c,
    ∃ y ∈ criticalZeroVertices K, G.Adj y x

noncomputable def criticalCrossDeletion {G : SimpleGraph V} (K : Allocation G) (k : ℕ) : Finset V :=
  (criticalCrossBlocks K k).biUnion (ownedCoreDeletion K)

theorem critical_cross_remaining_separated {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    {x : V} (hx : x ∈ criticalCleanOutside K k) (hkeep : x ∉ criticalCrossDeletion K k)
    {y : V} (hy : y ∈ criticalZeroVertices K) : ¬ G.Adj x y := by
  intro hxy
  obtain ⟨_,c,hc,hxc⟩ := critical_clean_outside_owner K k hx
  have hB := (mem_criticalSampleBlocks K k _).mpr ⟨c,hc,rfl⟩
  have hcross : closedWithin G K.C c.val ∈ criticalCrossBlocks K k :=
    mem_filter.mpr ⟨hB,c.val,mem_insert_self _ _,x,hxc,y,hy,hxy.symm⟩
  exact hkeep (mem_biUnion.mpr ⟨_,hcross,part_subset_fullBlock K c.val hxc⟩)

theorem critical_cross_zero_preserved {G : SimpleGraph V} (K : Allocation G) (k : ℕ) :
    Disjoint (criticalZeroVertices K) (criticalCrossDeletion K k) := by
  apply disjoint_left.mpr
  intro v hv hd
  obtain ⟨B,hB,hvB⟩ := mem_biUnion.mp hd
  have hg := criticalSampleBlocks_good K k ⟨B,(mem_filter.mp hB).1⟩
  have hn {c : V} (hc : c ∈ B) : c ∉ criticalZeroCore K := by
    intro hz
    have h1 := (mem_filter.mp hz).2
    have h2 := (mem_filter.mp (hg hc)).2.1
    omega
  rcases mem_union.mp hvB with hc | hq
  · exact hn hc ((ownedCoreDeletion_core_iff K _ (filter_subset _ _) (mem_filter.mp (hg hc)).1).mp hv)
  · obtain ⟨c,hc,hvc⟩ := mem_biUnion.mp hq
    exact disjoint_left.mp (retained_part_disjoint_owned K _ (filter_subset _ _)
      (mem_filter.mp (hg hc)).1 (hn hc)) hvc hv

theorem critical_cross_blocks_whole {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (c : K.C) (hc : CleanCoreAt G K.C (criticalGoodCores K k) c) :
    fullBlock K c.val ⊆ criticalCrossDeletion K k ∨
      Disjoint (fullBlock K c.val) (criticalCrossDeletion K k) := by
  by_cases h : closedWithin G K.C c.val ∈ criticalCrossBlocks K k
  · exact Or.inl (fun _ hv => mem_biUnion.mpr ⟨_,h,hv⟩)
  · apply Or.inr
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨B,hB,hxB⟩ := mem_biUnion.mp hx'
    obtain ⟨d,hd,rfl⟩ := (mem_criticalSampleBlocks K k B).mp (mem_filter.mp hB).1
    have he := critical_clean_fullBlocks_meet_eq K k hc hd ⟨x,mem_inter.mpr ⟨hx,hxB⟩⟩
    have hcd : c.val ∈ fullBlock K d.val := he ▸ mem_union_left _ (mem_insert_self _ _)
    have hin := (fullBlock_core_iff K d.property c.property).mp hcd
    exact h ((clean_closed_member_same G K.C _ hd hin).symm ▸ hB)

/-- A zero endpoint adjacent to a clean external point has a neighbor in
each of two disjoint sets outside the set of possible zero endpoints. -/
theorem critical_cross_endpoint_coloring {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G (2*k+3))
    (Y : Finset V) (hY : Y ⊆ criticalZeroVertices K)
    (hcross : ∀ y ∈ Y, ∃ x ∈ criticalCleanOutside K k, G.Adj y x) :
    ∃ col : V → Fin (2*k+2), ∀ y ∈ Y, ∀ z ∈ Y, G.Adj y z → col y ≠ col z := by
  have hoff (y : V) (hy : y ∈ Y) : y ∉ K.C := by
    intro hyC
    obtain ⟨x,hx,hyx⟩ := hcross y hy
    obtain ⟨_,c,hc,hxc⟩ := critical_clean_outside_owner K k hx
    have hg := hc.1 c (SimpleGraph.Reachable.refl c)
    have hpriv : x ∈ externalPrivateNeighbors G K.C c.val := (critical_good_private K k hK hg).symm ▸ hxc
    have he := ((mem_externalPrivateNeighbors G K.C c.val x).mp hpriv).2.2 y hyC hyx
    have hz := (ownedCoreDeletion_core_iff K _ (filter_subset _ _) hyC).mp (hY hy)
    have h1 := (mem_filter.mp hz).2
    have h2 := (mem_filter.mp hg).2.1
    rw [he] at h1
    omega
  have hdeg : DegenerateOn G (2*k+1) Y := by
    intro U hUY hne
    obtain ⟨y,hy⟩ := hne
    obtain ⟨x,hx,hyx⟩ := hcross y (hUY hy)
    obtain ⟨hxQ,c,hc,hxc⟩ := critical_clean_outside_owner K k hx
    have hg := hc.1 c (SimpleGraph.Reachable.refl c)
    have hcZ : c.val ∉ criticalZeroCore K := by
      intro hz
      have h1 := (mem_filter.mp hz).2
      have h2 := (mem_filter.mp hg).2.1
      omega
    have hxW := disjoint_left.mp (retained_part_disjoint_owned K _ (filter_subset _ _) c.property hcZ) hxc
    have hyQ := (mem_union.mp (hY (hUY hy))).resolve_left
      (fun hz => hoff y (hUY hy) (mem_filter.mp hz).1)
    obtain ⟨z,hz,hyz⟩ := mem_biUnion.mp hyQ
    have hzC := (mem_filter.mp hz).1
    let N := neighbors G U y
    have hzN : z ∉ N := fun h => hoff z (hUY (mem_filter.mp h).1) hzC
    have hxN : x ∉ insert z N := by
      intro hm
      rcases mem_insert.mp hm with he | hn
      · exact disjoint_left.mp K.disjoint (he.symm ▸ hzC) hxQ
      · exact hxW (hY (hUY (mem_filter.mp hn).1))
    have hsub : insert x (insert z N) ⊆ neighbors G univ y := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hh
      · exact mem_filter.mpr ⟨mem_univ _,hyx⟩
      rcases mem_insert.mp hh with rfl | hh
      · exact mem_filter.mpr ⟨mem_univ _,(K.part_adj _ hzC y hyz).symm⟩
      · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hh).2⟩
    have hn := (card_le_card hsub).trans (hMax y)
    rw [card_insert_of_notMem hxN,card_insert_of_notMem hzN] at hn
    exact ⟨y,hy,by change N.card ≤ _; omega⟩
  exact exists_greedy_coloring G (2*k+1) Y hdeg

/-- Color the designated zero endpoints. All witnesses of the same color
save simultaneously, including witnesses sharing their zero endpoint. -/
theorem critical_cross_block_budget {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G (2*k+3)) :
    ((criticalCrossBlocks K k).card : ℝ) ≤ (2*(k:ℝ)+2)*
      halfDeficit (G.induce {v | v ∉ criticalPurificationDeletion K k}) k := by
  let J := criticalCrossBlocks K k
  let δ := halfDeficit (G.induce {v | v ∉ criticalPurificationDeletion K k}) k
  have hs (b : J) : b.val ∈ criticalSampleBlocks K k := (mem_filter.mp b.property).1
  have hex (b : J) : ∃ c ∈ b.val, ∃ x ∈ K.part c, ∃ y ∈ criticalZeroVertices K, G.Adj y x :=
    (mem_filter.mp b.property).2
  choose owner ho point hx zero hz hedge using hex
  have hmatch (b : J) {B : Finset V} (hB : B ∈ criticalSampleBlocks K k)
      (h : owner b ∈ B) : b.val = B := by
    by_contra hn
    exact disjoint_left.mp (criticalSampleBlocks_pairwise K k _ (hs b) _ hB hn) (ho b) h
  have hP (b : J) : owner b ∈ criticalCleanCores K k := mem_biUnion.mpr ⟨b.val,hs b,ho b⟩
  have hc (b : J) : owner b ∈ K.C := (mem_filter.mp (critical_clean_cores_good K k (hP b))).1
  have hQ (b : J) : point b ∈ criticalCleanOutside K k := by
    obtain ⟨h,hclean⟩ := (critical_clean_cores_mem_iff K k).mp (hP b)
    exact mem_filter.mpr ⟨K.part_subset _ h (hx b),⟨owner b,h⟩,hclean,hx b⟩
  have hinj : Function.Injective point := by
    intro b d he
    have heo : owner b = owner d := by
      by_contra hn
      exact disjoint_left.mp (K.part_disjoint _ (hc b) _ (hc d) hn) (hx b) (he.symm ▸ hx d)
    exact Subtype.ext (hmatch b (hs d) (heo.symm ▸ ho d))
  let F : Finset V := univ.image owner
  have hF (B : Finset V) (hB : B ∈ criticalSampleBlocks K k) : (B ∩ F).card ≤ k+1 := by
    suffices (B ∩ F).card ≤ 1 by omega
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨huB,huF⟩ := mem_inter.mp hu
    obtain ⟨hvB,hvF⟩ := mem_inter.mp hv
    obtain ⟨b,_,rfl⟩ := mem_image.mp huF
    obtain ⟨d,_,rfl⟩ := mem_image.mp hvF
    exact congrArg owner (Subtype.ext ((hmatch b hB huB).trans (hmatch d hB hvB).symm))
  let Y := univ.image zero
  have hYW : Y ⊆ criticalZeroVertices K := by
    intro v hv
    obtain ⟨b,_,rfl⟩ := mem_image.mp hv
    exact hz b
  obtain ⟨col,hcol⟩ := critical_cross_endpoint_coloring K k hK hMax Y hYW (by
    intro v hv
    obtain ⟨b,_,rfl⟩ := mem_image.mp hv
    exact ⟨point b,hQ b,hedge b⟩)
  let fiber (i : Fin (2*k+2)) : Finset J := univ.filter fun b => col (zero b) = i
  have hpay (i : Fin (2*k+2)) : ((fiber i).card:ℝ) ≤ δ := by
    let E := (fiber i).image point
    let Z := (fiber i).image zero
    have hu (b : J) : zero b ∈ Y := mem_image_of_mem _ (mem_univ _)
    have keep (b : J) (hb : b ∈ fiber i) : col (zero b) = i := (mem_filter.mp hb).2
    have hE : E ⊆ (criticalCleanCores K k ∩ F).biUnion K.part := by
      intro x h
      obtain ⟨b,_,rfl⟩ := mem_image.mp h
      exact mem_biUnion.mpr ⟨owner b,mem_inter.mpr ⟨hP b,mem_image_of_mem _ (mem_univ _)⟩,hx b⟩
    have hZ : Z ⊆ criticalZeroVertices K := (image_subset_image (subset_univ _)).trans hYW
    have hi : ∀ y ∈ Z, ∀ z ∈ Z, ¬ G.Adj y z := by
      intro y hy z hzz ha
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hzz
      exact hcol _ (hu b) _ (hu d) ha ((keep b hb).trans (keep d hd).symm)
    have h := critical_cross_family_saving K k hK hMax F E Z hF hE hZ hi (by
      intro x h
      obtain ⟨b,hb,rfl⟩ := mem_image.mp h
      exact ⟨zero b,mem_image_of_mem _ hb,hedge b⟩)
    simpa only [E,card_image_of_injective _ hinj] using h
  have htotal : ∑ i : Fin (2*k+2), (fiber i).card = J.card := by
    have hh := card_eq_sum_card_fiberwise (f := fun b : J => col (zero b))
      (s := univ) (t := univ) (fun _ _ => mem_univ _)
    simpa only [card_univ,Fintype.card_coe] using hh.symm
  have hR : ∑ i : Fin (2*k+2), ((fiber i).card:ℝ) = J.card := by exact_mod_cast htotal
  have hsum := Finset.sum_le_sum (s := (univ : Finset (Fin (2*k+2)))) (fun i _ => hpay i)
  rw [hR] at hsum
  simpa [J,δ] using hsum

theorem critical_cross_deletion_budget {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G (2*k+3)) :
    ((criticalCrossDeletion K k).card:ℝ) ≤ 3*(2*(k:ℝ)+2)*(2*(k:ℝ)+2)*
      halfDeficit (G.induce {v | v ∉ criticalPurificationDeletion K k}) k := by
  have hb := card_biUnion_le (s := criticalCrossBlocks K k) (t := ownedCoreDeletion K)
  have hsum : (∑ b ∈ criticalCrossBlocks K k, (ownedCoreDeletion K b).card) =
      ∑ _b ∈ criticalCrossBlocks K k, 3*(2*k+2) := by
    apply sum_congr rfl
    intro b hb
    obtain ⟨c,hc,rfl⟩ := (mem_criticalSampleBlocks K k b).mp (mem_filter.mp hb).1
    exact critical_clean_fullBlock_card K k c hc
  rw [hsum] at hb
  simp only [sum_const,Nat.nsmul_eq_mul] at hb
  change (criticalCrossDeletion K k).card ≤ _ at hb
  have hR : ((criticalCrossDeletion K k).card:ℝ) ≤
      (criticalCrossBlocks K k).card * (3*(2*(k:ℝ)+2)) := by exact_mod_cast hb
  have hh := mul_le_mul_of_nonneg_left (critical_cross_block_budget K k hK hMax)
    (by positivity : 0 ≤ 3*(2*(k:ℝ)+2))
  linarith only [hR,hh]

end DirectionA
