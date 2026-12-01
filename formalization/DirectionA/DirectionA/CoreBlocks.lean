import DirectionA.PositiveRigidity

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

def TwinEdges (G : SimpleGraph V) (C : Finset V) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, G.Adj u v → closedWithin G C u = closedWithin G C v

theorem closedWithin_subset {G : SimpleGraph V} {C : Finset V} {u : V} (hu : u ∈ C) :
    closedWithin G C u ⊆ C := by
  classical
  exact insert_subset hu (filter_subset _ _)

theorem block_member_same {G : SimpleGraph V} {C : Finset V} (ht : TwinEdges G C)
    {u x : V} (hu : u ∈ C) (hx : x ∈ closedWithin G C u) :
    x ∈ C ∧ closedWithin G C x = closedWithin G C u := by
  classical
  refine ⟨closedWithin_subset hu hx, ?_⟩
  rcases mem_insert.mp hx with rfl | hx
  · rfl
  · exact (ht u hu x (mem_filter.mp hx).1 (mem_filter.mp hx).2).symm

theorem block_clique {G : SimpleGraph V} {C : Finset V} (ht : TwinEdges G C)
    {u : V} (hu : u ∈ C) :
    ∀ x ∈ closedWithin G C u, ∀ y ∈ closedWithin G C u, x ≠ y → G.Adj x y := by
  classical
  intro x hx y hy hxy
  have he := (block_member_same ht hu hx).2
  rw [← he] at hy
  rcases mem_insert.mp hy with hy | hy
  · exact (hxy hy.symm).elim
  · exact (mem_filter.mp hy).2

noncomputable def coreBlocks (G : SimpleGraph V) (C : Finset V) : Finset (Finset V) :=
  C.image (closedWithin G C)

theorem mem_coreBlocks (G : SimpleGraph V) (C S : Finset V) :
    S ∈ coreBlocks G C ↔ ∃ u ∈ C, closedWithin G C u = S := by
  classical exact mem_image

theorem coreBlocks_disjoint {G : SimpleGraph V} {C : Finset V} (ht : TwinEdges G C) :
    ∀ S ∈ coreBlocks G C, ∀ T ∈ coreBlocks G C, S ≠ T → Disjoint S T := by
  classical
  intro S hS T hT hST
  obtain ⟨u, hu, rfl⟩ := (mem_coreBlocks G C S).mp hS
  obtain ⟨v, hv, rfl⟩ := (mem_coreBlocks G C T).mp hT
  apply disjoint_left.mpr
  intro x hxu hxv
  exact hST ((block_member_same ht hu hxu).2.symm.trans (block_member_same ht hv hxv).2)

theorem coreBlocks_cover (G : SimpleGraph V) (C : Finset V) :
    (coreBlocks G C).biUnion id = C := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨S, hS, hxS⟩ := mem_biUnion.mp hx
    obtain ⟨u, hu, rfl⟩ := (mem_coreBlocks G C S).mp hS
    exact closedWithin_subset hu hxS
  · intro hx
    exact mem_biUnion.mpr ⟨closedWithin G C x, mem_image.mpr ⟨x, hx, rfl⟩, mem_insert_self _ _⟩

theorem coreBlocks_no_cross {G : SimpleGraph V} {C : Finset V} (ht : TwinEdges G C)
    {S T : Finset V} (hS : S ∈ coreBlocks G C) (hT : T ∈ coreBlocks G C) (hST : S ≠ T) :
    ∀ x ∈ S, ∀ y ∈ T, ¬ G.Adj x y := by
  classical
  obtain ⟨u, hu, rfl⟩ := (mem_coreBlocks G C S).mp hS
  obtain ⟨v, hv, rfl⟩ := (mem_coreBlocks G C T).mp hT
  intro x hx y hy hadj
  have hxC := (block_member_same ht hu hx).1
  have hyC := (block_member_same ht hv hy).1
  exact hST ((block_member_same ht hu hx).2.symm.trans
    ((ht x hxC y hyC hadj).trans (block_member_same ht hv hy).2))

private theorem walk_preserves {U : Type*} {α : Type*} (H : SimpleGraph U) (f : U → α)
    (he : ∀ x y, H.Adj x y → f x = f y) {x y : U} (p : H.Walk x y) : f x = f y := by
  induction p with
  | nil => rfl
  | cons h p ih => exact (he _ _ h).trans ih

/-- The core block is exactly the actual connected component of the induced
core graph, not merely an auxiliary clique partition. -/
theorem core_reachable_iff {G : SimpleGraph V} {C : Finset V} (ht : TwinEdges G C)
    (u v : {x // x ∈ (C : Set V)}) :
    (G.induce (C : Set V)).Reachable u v ↔ v.val ∈ closedWithin G C u.val := by
  classical
  constructor
  · rintro ⟨p⟩
    have he := walk_preserves (G.induce (C : Set V)) (fun x => closedWithin G C x.val)
      (fun x y h => ht x.val x.property y.val y.property h) p
    rw [he]
    exact mem_insert_self _ _
  · intro hv
    rcases mem_insert.mp hv with he | hv
    · have hue : u = v := Subtype.ext he.symm
      subst v
      exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (G := G.induce (C : Set V)) (mem_filter.mp hv).2

theorem equality_core_blocks {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (hlarge : 2 * k + 4 ≤ Δ) (hΔ : MaxDegreeLE G Δ) (heq : deficit G Δ k = 0) :
    ∀ u ∈ K.C,
      (∀ x ∈ closedWithin G K.C u, ∀ y ∈ closedWithin G K.C u, x ≠ y → G.Adj x y) ∧
      (∀ x ∈ closedWithin G K.C u, (K.part x).card = (K.part u).card) ∧
      (closedWithin G K.C u).card + (K.part u).card = Δ + 1 ∧
      2 * k + 3 ≤ (closedWithin G K.C u).card := by
  classical
  have hedge := equality_core_edge_rigidity K Δ k hlarge hΔ heq
  have ht : TwinEdges G K.C := fun u hu v hv hadj => (hedge u hu v hv hadj).1
  have hs := equality_optimal_saturated K Δ k hlarge hΔ heq
  intro u hu
  refine ⟨block_clique ht hu, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · rfl
    · exact (hedge u hu x (mem_filter.mp hx).1 (mem_filter.mp hx).2).2.symm
  · rw [card_closedWithin]
    have hh := (hs u hu).2
    omega
  · rw [card_closedWithin]
    have hh := (hs u hu).2
    have ha := (optimal_parameter_bounds Δ k _ hlarge (hs u hu).1).2
    omega

end DirectionA
