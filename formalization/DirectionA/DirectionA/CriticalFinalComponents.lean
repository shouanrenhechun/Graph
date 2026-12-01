import DirectionA.CriticalMatchingDeletion
import DirectionA.CriticalZeroCrossExclusion

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

def CriticalWholeBlocks {G : SimpleGraph V} (K : Allocation G) (k : ℕ) (X : Finset V) : Prop :=
  ∀ c : K.C, CleanCoreAt G K.C (criticalGoodCores K k) c →
    ∀ x ∈ fullBlock K c.val, x ∉ X → Disjoint (fullBlock K c.val) X

theorem critical_remaining_external_split {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (X : Finset V) (hbase : criticalPurificationDeletion K k ⊆ X)
    {q : V} (hq : q ∈ K.Q) (hkeep : q ∉ X) :
    q ∈ criticalZeroVertices K ∨ q ∈ criticalCleanOutside K k := by
  have hn : q ∉ criticalPurificationDeletion K k := fun hh => hkeep (hbase hh)
  rcases mem_union.mp ((critical_remaining_vertex_iff K k q).mp hn) with hz | hp
  · exact Or.inl hz
  rcases mem_union.mp hp with hc | hc
  · exact (disjoint_left.mp K.disjoint
      ((critical_clean_cores_good K k hc |> mem_filter.mp).1) hq).elim
  · obtain ⟨c,hc,hqc⟩ := mem_biUnion.mp hc
    obtain ⟨hcC,hclean⟩ := (critical_clean_cores_mem_iff K k).mp hc
    exact Or.inr (mem_filter.mpr ⟨hq,⟨c,hcC⟩,hclean,hqc⟩)

theorem critical_final_zero_closed {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G (2*k+3))
    (X : Finset V) (hbase : criticalPurificationDeletion K k ⊆ X)
    (hcross : ∀ q ∈ criticalCleanOutside K k, q ∉ X →
      ∀ z ∈ criticalZeroVertices K, ¬ G.Adj q z) :
    ∀ x ∈ criticalZeroVertices K, ∀ y, y ∉ X → G.Adj x y → y ∈ criticalZeroVertices K := by
  intro x hx y hykeep hxy
  have hyCQ : y ∈ K.C ∪ K.Q := by rw [K.union_eq]; exact mem_univ _
  rcases mem_union.mp hyCQ with hyC | hyQ
  · have hybase : y ∉ criticalPurificationDeletion K k := fun hh => hykeep (hbase hh)
    rcases critical_retained_core_types K k hyC hybase with ha | ⟨hg,_⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hyC,ha⟩)
    · exact (critical_good_avoids_zero K k hK hMax hg hx hxy.symm).elim
  · rcases critical_remaining_external_split K k X hbase hyQ hykeep with hz | hp
    · exact hz
    · exact (hcross y hp hykeep x hx hxy.symm).elim

theorem critical_final_positive_closed {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G (2*k+3))
    (X : Finset V) (hbase : criticalPurificationDeletion K k ⊆ X)
    (hpositive : ∀ q ∈ criticalCleanOutside K k, q ∉ X →
      ∀ r ∈ criticalCleanOutside K k, r ∉ X → ¬ G.Adj q r)
    (hcross : ∀ q ∈ criticalCleanOutside K k, q ∉ X →
      ∀ z ∈ criticalZeroVertices K, ¬ G.Adj q z)
    (c : K.C) (hc : CleanCoreAt G K.C (criticalGoodCores K k) c)
    (hwhole : Disjoint (fullBlock K c.val) X) :
    ∀ x ∈ fullBlock K c.val, ∀ y, y ∉ X → G.Adj x y → y ∈ fullBlock K c.val := by
  intro x hx y hykeep hxy
  rcases mem_union.mp hx with hxC | hxP
  · have hxg := clean_closed_good G K.C _ hc hxC
    have hyN : y ∈ neighbors G univ x := mem_filter.mpr ⟨mem_univ _,hxy⟩
    rw [critical_good_saturated K k hMax hxg] at hyN
    rcases mem_union.mp hyN with hyC | hyP
    · have hh : y ∈ closedWithin G K.C x := mem_insert_of_mem hyC
      rw [clean_closed_member_same G K.C _ hc hxC] at hh
      exact mem_union_left _ hh
    · exact mem_union_right _ (mem_biUnion.mpr ⟨x,hxC,hyP⟩)
  · obtain ⟨d,hd,hxd⟩ := mem_biUnion.mp hxP
    have hdg := clean_closed_good G K.C _ hc hd
    have hp : x ∈ externalPrivateNeighbors G K.C d := (critical_good_private K k hK hdg).symm ▸ hxd
    have hxP : x ∈ criticalCleanOutside K k := by
      let d' : K.C := ⟨d,closedWithin_subset c.property hd⟩
      have hdclean := cleanCoreAt_reachable G K.C _ hc
        ((clean_reachable_iff_closed G K.C _ hc d').mpr hd)
      exact mem_filter.mpr ⟨K.part_subset d d'.property hxd,d',hdclean,hxd⟩
    have hxkeep : x ∉ X := fun hh => disjoint_left.mp hwhole
      (mem_union_right _ (mem_biUnion.mpr ⟨d,hd,hxd⟩)) hh
    have hyCQ : y ∈ K.C ∪ K.Q := by rw [K.union_eq]; exact mem_univ _
    rcases mem_union.mp hyCQ with hyC | hyQ
    · have he := ((mem_externalPrivateNeighbors G K.C d x).mp hp).2.2 y hyC hxy.symm
      exact mem_union_left _ (he.symm ▸ hd)
    · rcases critical_remaining_external_split K k X hbase hyQ hykeep with hz | hyP
      · exact (hcross x hxP hxkeep y hz hxy).elim
      · exact (hpositive x hxP hxkeep y hyP hykeep hxy).elim

noncomputable def reachable_component_iso_of_iso {A B : Type*} {F : SimpleGraph A} {H : SimpleGraph B}
    (e : F ≃g H) (u : A) :
    F.induce {z | F.Reachable u z} ≃g H.induce {z | H.Reachable (e u) z} where
  toFun z := ⟨e z.val,z.property.map e.toHom⟩
  invFun z := ⟨e.symm z.val,by simpa using z.property.map e.symm.toHom⟩
  left_inv z := Subtype.ext (e.symm_apply_apply z.val)
  right_inv z := Subtype.ext (e.apply_symm_apply z.val)
  map_rel_iff' := e.map_rel_iff

noncomputable def critical_zero_remainder_iso {G : SimpleGraph V} (K : Allocation G) (X : Finset V)
    (hzero : Disjoint (criticalZeroVertices K) X) :
    G.induce (criticalZeroVertices K : Set V) ≃g
      (G.induce {v | v ∉ X}).induce {v | v.val ∈ criticalZeroVertices K} where
  toFun z := ⟨⟨z.val,fun hh => disjoint_left.mp hzero z.property hh⟩,z.property⟩
  invFun z := ⟨z.val.val,z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem critical_final_zero_models {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G (2*k+3))
    (X : Finset V) (hbase : criticalPurificationDeletion K k ⊆ X)
    (hzero : Disjoint (criticalZeroVertices K) X)
    (hcross : ∀ q ∈ criticalCleanOutside K k, q ∉ X →
      ∀ z ∈ criticalZeroVertices K, ¬ G.Adj q z)
    (x : {v // v ∉ X}) (hx : x.val ∈ criticalZeroVertices K) :
    HalfComponentModel ((G.induce {v | v ∉ X}).induce
      {z | (G.induce {v | v ∉ X}).Reachable x z}) (2*k+3) := by
  let R := G.induce {v | v ∉ X}
  let S : Set {v // v ∉ X} := {v | v.val ∈ criticalZeroVertices K}
  have hclosed : ∀ z ∈ S, ∀ w, R.Adj z w → w ∈ S :=
    fun z hz w hzw => critical_final_zero_closed K k hK hMax X hbase hcross z.val hz w.val w.property hzw
  let u : {v // v ∈ (criticalZeroVertices K : Set V)} := ⟨x.val,hx⟩
  let e := critical_zero_remainder_iso K X hzero
  let f := (reachable_component_iso_of_iso e u).trans (closed_induced_component_iso R S hclosed (e u))
  letI : Fintype {z | (G.induce (criticalZeroVertices K : Set V)).Reachable u z} := Fintype.ofFinite _
  letI : Fintype {z | R.Reachable x z} := Fintype.ofFinite _
  exact halfComponentModel_iso f (2*k+3) (critical_zero_models_without_equality K k hK.1 hMax u)

theorem critical_final_positive_block_iso {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hK : IsLeastEdgeMinimumCore G K.C) (X : Finset V)
    (hpositive : ∀ q ∈ criticalCleanOutside K k, q ∉ X →
      ∀ r ∈ criticalCleanOutside K k, r ∉ X → ¬ G.Adj q r)
    (c : K.C) (hc : CleanCoreAt G K.C (criticalGoodCores K k) c)
    (hwhole : Disjoint (fullBlock K c.val) X) :
    Nonempty (corona (2*k+2) 2 ≃g G.induce (fullBlock K c.val : Set V)) := by
  have hout : ∀ d ∈ closedWithin G K.C c.val, ∀ x ∈ K.part d,
      x ∈ criticalCleanOutside K k ∧ x ∉ X := by
    intro d hd x hxd
    let d' : K.C := ⟨d,closedWithin_subset c.property hd⟩
    have hdc := cleanCoreAt_reachable G K.C _ hc
      ((clean_reachable_iff_closed G K.C _ hc d').mpr hd)
    exact ⟨mem_filter.mpr ⟨K.part_subset d d'.property hxd,d',hdc,hxd⟩,
      fun hh => disjoint_left.mp hwhole (mem_union_right _ (mem_biUnion.mpr ⟨d,hd,hxd⟩)) hh⟩
  have hi := private_block_corona_iso K (closedWithin G K.C c.val) 2 (closedWithin_subset c.property)
    (fun d hd => (mem_filter.mp (clean_closed_good G K.C _ hc hd)).2.1)
    (critical_sample_block_clique K k hc) (by
      intro d hd x hx e he hed
      have hp : x ∈ externalPrivateNeighbors G K.C d :=
        (critical_good_private K k hK (clean_closed_good G K.C _ hc hd)).symm ▸ hx
      exact ((mem_externalPrivateNeighbors G K.C d x).mp hp).2.2 e
        (closedWithin_subset c.property he) hed) (by
      intro d hd e he x hx y hy
      exact hpositive x (hout d hd x hx).1 (hout d hd x hx).2
        y (hout e he y hy).1 (hout e he y hy).2)
  rw [(critical_clean_core_component_iso K k c hc).1] at hi
  exact hi

theorem critical_final_positive_component {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G (2*k+3))
    (X : Finset V) (hbase : criticalPurificationDeletion K k ⊆ X)
    (hpositive : ∀ q ∈ criticalCleanOutside K k, q ∉ X →
      ∀ r ∈ criticalCleanOutside K k, r ∉ X → ¬ G.Adj q r)
    (hcross : ∀ q ∈ criticalCleanOutside K k, q ∉ X →
      ∀ z ∈ criticalZeroVertices K, ¬ G.Adj q z)
    (c : K.C) (hc : CleanCoreAt G K.C (criticalGoodCores K k) c)
    (hwhole : Disjoint (fullBlock K c.val) X)
    (x : {v // v ∉ X}) (hx : x.val ∈ fullBlock K c.val) :
    Nonempty (corona (2*k+2) 2 ≃g (G.induce {v | v ∉ X}).induce
      {z | (G.induce {v | v ∉ X}).Reachable x z}) := by
  let T := {v // v ∉ X}
  let R := G.induce {v | v ∉ X}
  let B := fullBlock K c.val
  have hcKeep : c.val ∉ X := fun hh => disjoint_left.mp hwhole
    (mem_union_left _ (mem_insert_self _ _)) hh
  let u : T := ⟨c.val,hcKeep⟩
  have hn := critical_final_positive_closed K k hK hMax X hbase hpositive hcross c hc hwhole
  have hroot : ∀ y : T, R.Reachable u y ↔ y.val ∈ B := by
    intro y
    constructor
    · rintro ⟨p⟩
      have hw : ∀ {a b : T}, R.Walk a b → a.val ∈ B → b.val ∈ B := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons a b d hab q ih => exact fun ha => ih (hn a.val ha b.val b.property hab)
      exact hw p (mem_union_left _ (mem_insert_self _ _))
    · intro hy
      have hkeep : ∀ d ∈ closedWithin G K.C c.val, d ∉ X :=
        fun d hd hh => disjoint_left.mp hwhole (mem_union_left _ hd) hh
      have hreach : ∀ d (hd : d ∈ closedWithin G K.C c.val),
          R.Reachable u ⟨d,hkeep d hd⟩ := by
        intro d hd
        rcases mem_insert.mp hd with he | hd
        · have hh : u = (⟨d,hkeep d (mem_insert.mpr (Or.inl he))⟩ : T) := Subtype.ext he.symm
          rw [← hh]
        · exact SimpleGraph.Adj.reachable (G := R) (mem_filter.mp hd).2
      rcases mem_union.mp hy with hyC | hyP
      · exact hreach y.val hyC
      · obtain ⟨d,hd,hyd⟩ := mem_biUnion.mp hyP
        exact (hreach d hd).trans (show R.Adj ⟨d,hkeep d hd⟩ y from
          K.part_adj d (closedWithin_subset c.property hd) y.val hyd).reachable
  have hux := (hroot x).mpr hx
  have hiff : ∀ y : T, R.Reachable x y ↔ y.val ∈ B := by
    intro y
    exact ⟨fun hy => (hroot y).mp (hux.trans hy),fun hy => hux.symm.trans ((hroot y).mpr hy)⟩
  let e : G.induce (B : Set V) ≃g R.induce {y | R.Reachable x y} :=
    { toEquiv :=
      { toFun := fun z => ⟨⟨z.val,fun hh => disjoint_left.mp hwhole z.property hh⟩,(hiff _).mpr z.property⟩
        invFun := fun z => ⟨z.val.val,(hiff z.val).mp z.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }
  obtain ⟨f⟩ := critical_final_positive_block_iso K k hK X hpositive c hc hwhole
  exact ⟨f.trans e⟩

/-- Component bridge for an actual final deletion: all premises are explicit
finite-set preservation and actual graph-edge exclusion properties. -/
theorem critical_final_component_models {G : SimpleGraph V} (K : Allocation G) (k : ℕ)
    (hK : IsLeastEdgeMinimumCore G K.C) (hMax : MaxDegreeLE G (2*k+3))
    (X : Finset V) (hbase : criticalPurificationDeletion K k ⊆ X)
    (hzero : Disjoint (criticalZeroVertices K) X) (hwhole : CriticalWholeBlocks K k X)
    (hpositive : ∀ q ∈ criticalCleanOutside K k, q ∉ X →
      ∀ r ∈ criticalCleanOutside K k, r ∉ X → ¬ G.Adj q r)
    (hcross : ∀ q ∈ criticalCleanOutside K k, q ∉ X →
      ∀ z ∈ criticalZeroVertices K, ¬ G.Adj q z) :
    ∀ x : {v // v ∉ X}, CriticalComponentModel ((G.induce {v | v ∉ X}).induce
      {z | (G.induce {v | v ∉ X}).Reachable x z}) k := by
  intro x
  by_cases hxZ : x.val ∈ criticalZeroVertices K
  · exact Or.inl (critical_final_zero_models K k hK hMax X hbase hzero hcross x hxZ)
  · right
    have hxbase : x.val ∉ criticalPurificationDeletion K k := fun hh => x.property (hbase hh)
    have hp := (mem_union.mp ((critical_remaining_vertex_iff K k x.val).mp hxbase)).resolve_left hxZ
    obtain ⟨c,hc,hxB⟩ : ∃ c : K.C, CleanCoreAt G K.C (criticalGoodCores K k) c ∧
        x.val ∈ fullBlock K c.val := by
      rcases mem_union.mp hp with hxC | hxP
      · obtain ⟨hcC,hc⟩ := (critical_clean_cores_mem_iff K k).mp hxC
        exact ⟨⟨x.val,hcC⟩,hc,mem_union_left _ (mem_insert_self _ _)⟩
      · obtain ⟨c,hc,hxc⟩ := mem_biUnion.mp hxP
        obtain ⟨hcC,hclean⟩ := (critical_clean_cores_mem_iff K k).mp hc
        exact ⟨⟨c,hcC⟩,hclean,part_subset_fullBlock K c hxc⟩
    exact critical_final_positive_component K k hK hMax X hbase hpositive hcross c hc
      (hwhole c hc x.val hxB x.property) x hxB

end DirectionA
