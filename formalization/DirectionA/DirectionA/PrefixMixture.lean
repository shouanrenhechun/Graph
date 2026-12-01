import DirectionA.PrefixProbability

namespace DirectionA
open Finset ForestBipartite DominationTransfer MeasureTheory
open scoped BigOperators Interval
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def earlierPrefix (π : Orders V) (u v : V) : Finset V := by
  classical exact univ.filter fun x => orderRank π x < min (orderRank π u) (orderRank π v)

theorem earlierPrefix_comm (π : Orders V) (u v : V) : earlierPrefix π u v = earlierPrefix π v u := by
  classical simp only [earlierPrefix, min_comm]

theorem earlierPrefix_subset (π : Orders V) (u v : V) :
    earlierPrefix π u v ⊆ prefixRemainder ∅ u v := by
  classical
  intro x hx
  have hr := (mem_filter.mp hx).2
  have hxu : x ≠ u := by intro he; subst x; exact (not_lt_of_ge (min_le_left _ _)) hr
  have hxv : x ≠ v := by intro he; subst x; exact (not_lt_of_ge (min_le_right _ _)) hr
  simp [prefixRemainder, hxu, hxv]

theorem orderedPrefix_earlierPrefix (S : Finset V) (u v : V) (π : Orders V)
    (hp : HasOrderedPrefix S u v π) : earlierPrefix π u v = S := by
  classical
  have horder : orderRank π u < orderRank π v := by have hh := hp.1; have hi := hp.2.1; omega
  ext x
  simp only [earlierPrefix, mem_filter, mem_univ, true_and]
  rw [min_eq_left horder.le, hp.1]
  exact (hp.2.2 x).symm

theorem orderedPrefix_adjacent (S : Finset V) (u v : V) (π : Orders V)
    (hp : HasOrderedPrefix S u v π) : LocallyAdjacent univ u v π := by
  intro z hz hzu hzv
  have hne : orderRank π z ≠ S.card := by
    rw [← hp.1]
    exact fun he => hzu (orderRank_injective π he)
  rw [hp.1, hp.2.1]
  omega

theorem adjacent_rank_successor (π : Orders V) {u v : V}
    (hl : LocallyAdjacent univ u v π) (horder : orderRank π u < orderRank π v) :
    orderRank π v = orderRank π u + 1 := by
  classical
  have hset : (univ.filter fun x => orderRank π x < orderRank π v) =
      insert u (univ.filter fun x => orderRank π x < orderRank π u) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases hzu : z = u
    · subst z; simp [horder]
    · by_cases hzv : z = v
      · subst z; simp [Ne.symm (by intro he; subst v; omega : u ≠ v), not_lt_of_gt horder]
      · simp only [hzu, false_or]
        exact (hl z (mem_univ _) hzu hzv).symm
  rw [← before_univ_eq_rank π v]
  change (univ.filter fun x => orderRank π x < orderRank π v).card = _
  rw [hset, card_insert_of_notMem (by simp)]
  change before univ (orderRank π) u + 1 = _
  rw [before_univ_eq_rank]

theorem orderedPrefix_of_adjacent (π : Orders V) {u v : V}
    (hl : LocallyAdjacent univ u v π) (horder : orderRank π u < orderRank π v) :
    HasOrderedPrefix (earlierPrefix π u v) u v π := by
  classical
  have hcard : (earlierPrefix π u v).card = orderRank π u := by
    change (univ.filter fun x => orderRank π x < min (orderRank π u) (orderRank π v)).card = _
    rw [min_eq_left horder.le]
    exact before_univ_eq_rank π u
  refine ⟨hcard.symm, ?_, ?_⟩
  · rw [hcard]
    exact adjacent_rank_successor π hl horder
  · intro x
    rw [hcard]
    simp only [earlierPrefix, mem_filter, mem_univ, true_and, min_eq_left horder.le]

noncomputable def prefixWeight (f : Finset V → ℝ) (S : Finset V) (u v : V) (π : Orders V) : ℝ := by
  classical exact if HasOrderedPrefix S u v π then f S else 0

noncomputable def adjacentPrefixStatistic (f : Finset V → ℝ) (u v : V) (π : Orders V) : ℝ := by
  classical exact if LocallyAdjacent univ u v π then f (earlierPrefix π u v) else 0

theorem adjacent_prefix_partition (f : Finset V → ℝ) {u v : V} (huv : u ≠ v) (π : Orders V) :
    adjacentPrefixStatistic f u v π =
      ∑ S ∈ (prefixRemainder ∅ u v).powerset,
        (prefixWeight f S u v π + prefixWeight f S v u π) := by
  classical
  let T := prefixRemainder ∅ u v
  let S₀ := earlierPrefix π u v
  have hS₀ : S₀ ∈ T.powerset := mem_powerset.mpr (earlierPrefix_subset π u v)
  have hzero : ∀ S ∈ T.powerset, S ≠ S₀ →
      prefixWeight f S u v π + prefixWeight f S v u π = 0 := by
    intro S hS hne
    have hn₁ : ¬HasOrderedPrefix S u v π := fun hp => hne (orderedPrefix_earlierPrefix S u v π hp).symm
    have hn₂ : ¬HasOrderedPrefix S v u π := by
      intro hp
      apply hne
      rw [← orderedPrefix_earlierPrefix S v u π hp, earlierPrefix_comm π v u]
    simp only [prefixWeight, ite_eq_right hn₁, ite_eq_right hn₂, add_zero]
  rw [sum_eq_single S₀ hzero (fun hnot => (hnot hS₀).elim)]
  by_cases hl : LocallyAdjacent univ u v π
  · unfold adjacentPrefixStatistic
    rw [ite_eq_left hl]
    by_cases horder : orderRank π u < orderRank π v
    · have hp : HasOrderedPrefix S₀ u v π := orderedPrefix_of_adjacent π hl horder
      have hn : ¬HasOrderedPrefix S₀ v u π := by
        intro hq
        have he₁ := hp.1
        have he₂ := hq.2.1
        omega
      simp only [prefixWeight, ite_eq_left hp, ite_eq_right hn, add_zero]
      rfl
    · have hne : orderRank π u ≠ orderRank π v := fun he => huv (orderRank_injective π he)
      have hrev : orderRank π v < orderRank π u := by omega
      have hlrev := (locallyAdjacent_symm univ u v π).mp hl
      have hp : HasOrderedPrefix S₀ v u π := by
        have hh := orderedPrefix_of_adjacent π hlrev hrev
        rwa [earlierPrefix_comm π v u] at hh
      have hn : ¬HasOrderedPrefix S₀ u v π := by
        intro hq
        have he₁ := hp.1
        have he₂ := hq.2.1
        omega
      simp only [prefixWeight, ite_eq_right hn, ite_eq_left hp, zero_add]
      rfl
  · have hn₁ : ¬HasOrderedPrefix S₀ u v π := fun hp => hl (orderedPrefix_adjacent S₀ u v π hp)
    have hn₂ : ¬HasOrderedPrefix S₀ v u π := fun hp =>
      hl ((locallyAdjacent_symm univ v u π).mp (orderedPrefix_adjacent S₀ v u π hp))
    simp only [adjacentPrefixStatistic, ite_eq_right hl, prefixWeight, ite_eq_right hn₁, ite_eq_right hn₂, add_zero]

theorem prefixWeight_sum (f : Finset V → ℝ) (S : Finset V) (u v : V) :
    (∑ π : Orders V, prefixWeight f S u v π) = (prefixOrders S u v).card * f S := by
  classical
  calc
    _ = ∑ _π ∈ prefixOrders S u v, f S := by simp only [prefixOrders, prefixWeight, sum_filter]
    _ = _ := by simp

theorem prefixRemainder_sdiff (S : Finset V) (u v : V) :
    prefixRemainder S u v = prefixRemainder ∅ u v \ S := by
  classical
  ext x
  simp only [prefixRemainder, mem_sdiff, mem_univ, true_and, mem_insert, not_or, notMem_empty]
  tauto

end DirectionA
