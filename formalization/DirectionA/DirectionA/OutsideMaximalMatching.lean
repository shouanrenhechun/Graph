import DirectionA.PreMatchingStructure
import DirectionA.MatchingSavings

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def matchingEndpoints (M : Finset (V × V)) : Finset V := M.biUnion fun e => {e.1, e.2}

def IsOutsideMatching (G : SimpleGraph V) (R : Finset V) (M : Finset (V × V)) : Prop :=
  DisjointEdgeEndpoints M ∧ ∀ e ∈ M, e.1 ∈ R ∧ e.2 ∈ R ∧ G.Adj e.1 e.2

theorem matching_endpoints_mem (M : Finset (V × V)) {e : V × V} (he : e ∈ M) :
    e.1 ∈ matchingEndpoints M ∧ e.2 ∈ matchingEndpoints M := by
  classical
  exact ⟨mem_biUnion.mpr ⟨e, he, mem_insert_self _ _⟩,
    mem_biUnion.mpr ⟨e, he, mem_insert_of_mem (mem_singleton_self _)⟩⟩

theorem matchingEndpoints_card_bound (M : Finset (V × V)) : (matchingEndpoints M).card ≤ 2 * M.card := by
  classical
  calc
    _ ≤ ∑ e ∈ M, ({e.1, e.2} : Finset V).card := card_biUnion_le
    _ ≤ ∑ _e ∈ M, (2 : ℕ) := sum_le_sum (fun e he => card_le_two)
    _ = _ := by simp [Nat.mul_comm]

theorem matching_insert_uncovered (G : SimpleGraph V) (R : Finset V) (M : Finset (V × V))
    (hM : IsOutsideMatching G R M) {x y : V} (hx : x ∈ R) (hy : y ∈ R) (ha : G.Adj x y)
    (hxn : x ∉ matchingEndpoints M) (hyn : y ∉ matchingEndpoints M) :
    IsOutsideMatching G R (insert (x, y) M) := by
  classical
  constructor
  · apply pairwiseBlocks_insert M (fun e => ({e.1, e.2} : Finset V)) hM.1
    intro e he
    apply disjoint_left.mpr
    intro z hz hze
    have hzM : z ∈ matchingEndpoints M := mem_biUnion.mpr ⟨e, he, hze⟩
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with hzx | hzy
    · exact hxn (hzx ▸ hzM)
    · exact hyn (hzy ▸ hzM)
  · intro e he
    rcases mem_insert.mp he with he | he
    · subst e; exact ⟨hx, hy, ha⟩
    · exact hM.2 e he

/-- A finite maximum-cardinality matching is maximal: every remaining
edge has at least one matched endpoint. -/
theorem exists_maximal_outside_matching (G : SimpleGraph V) (R : Finset V) :
    ∃ M : Finset (V × V), IsOutsideMatching G R M ∧
      ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → x ∈ matchingEndpoints M ∨ y ∈ matchingEndpoints M := by
  classical
  let candidates := (R ×ˢ R).powerset.filter (IsOutsideMatching G R)
  have hempty : ∅ ∈ candidates := by
    apply mem_filter.mpr
    refine ⟨mem_powerset.mpr (empty_subset _), ?_⟩
    constructor
    · intro e he; exact (notMem_empty _ he).elim
    · intro e he; exact (notMem_empty _ he).elim
  obtain ⟨M, hMc, hmax⟩ := candidates.exists_max_image Finset.card ⟨∅, hempty⟩
  have hM : IsOutsideMatching G R M := (mem_filter.mp hMc).2
  have hMR : M ⊆ R ×ˢ R := mem_powerset.mp (mem_filter.mp hMc).1
  refine ⟨M, hM, ?_⟩
  intro x hx y hy ha
  by_contra hn
  have hxn : x ∉ matchingEndpoints M := fun hh => hn (Or.inl hh)
  have hyn : y ∉ matchingEndpoints M := fun hh => hn (Or.inr hh)
  have hnew := matching_insert_uncovered G R M hM hx hy ha hxn hyn
  have hins : insert (x, y) M ∈ candidates := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset (mem_product.mpr ⟨hx, hy⟩) hMR), hnew⟩
  have hnot : (x, y) ∉ M := fun hh => hxn (matching_endpoints_mem M hh).1
  have hc := hmax (insert (x, y) M) hins
  rw [card_insert_of_notMem hnot] at hc
  omega

theorem maximal_matching_remaining_independent (G : SimpleGraph V) (R : Finset V) (M : Finset (V × V))
    (hmax : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → x ∈ matchingEndpoints M ∨ y ∈ matchingEndpoints M) :
    ∀ x ∈ R \ matchingEndpoints M, ∀ y ∈ R \ matchingEndpoints M, ¬ G.Adj x y := by
  intro x hx y hy ha
  rcases hmax x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 ha with hh | hh
  · exact (mem_sdiff.mp hx).2 hh
  · exact (mem_sdiff.mp hy).2 hh

end DirectionA
