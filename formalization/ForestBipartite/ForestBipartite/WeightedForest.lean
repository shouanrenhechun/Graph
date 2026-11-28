import ForestBipartite.RankProbability

namespace ForestBipartite
open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def probability (d : ℕ) : ℝ := (min 2 (d + 1) : ℕ) / (d + 1 : ℝ)

noncomputable def closedWithin (G : SimpleGraph V) (C : Finset V) (v : V) : Finset V :=
  insert v (neighbors G C v)

theorem card_closedWithin (G : SimpleGraph V) (C : Finset V) (v : V) :
    (closedWithin G C v).card = degreeIn G C v + 1 := by
  classical
  apply card_insert_of_notMem
  simp [neighbors, SimpleGraph.irrefl]

theorem hits_closedWithin (G : SimpleGraph V) (C : Finset V) (v : V) :
    hits (closedWithin G C v) v =
      (Fintype.card (Orders V) : ℝ) * probability (degreeIn G C v) := by
  classical
  have hc := hits_count (closedWithin G C v) v (mem_insert_self _ _)
  rw [card_closedWithin] at hc
  unfold probability
  have hd : (degreeIn G C v : ℝ) + 1 ≠ 0 := by positivity
  rw [← mul_div_assoc]
  apply (eq_div_iff hd).mpr
  convert hc using 1 <;> push_cast <;> ring

/-- Paper Lemma 3.1, proved by counting all finite orders. The returned order
also certifies acyclicity, and is retained by the completion construction. -/
theorem weighted_forest (G : SimpleGraph V) (C : Finset V) (w : V → ℝ) :
    ∃ rank : V → ℕ, Function.Injective rank ∧
      ∃ F : Finset V, F ⊆ C ∧ OneEarlier G rank F ∧
        ∑ v ∈ C, w v * probability (degreeIn G C v) ≤ ∑ v ∈ F, w v := by
  classical
  letI : Nonempty (Orders V) := ⟨Fintype.equivFin V⟩
  let F : Orders V → Finset V := fun π => C.filter fun v =>
    before (closedWithin G C v) (orderRank π) v < 2
  let W : Orders V → ℝ := fun π => ∑ v ∈ F π, w v
  obtain ⟨π, hπ, hmax⟩ := (univ : Finset (Orders V)).exists_max_image W univ_nonempty
  have hcert : OneEarlier G (orderRank π) (F π) := by
    intro v hv x hx y hy hvx hvy hrx hry
    have hcount : ((closedWithin G C v).filter
        fun u => orderRank π u < orderRank π v).card ≤ 1 := by
      have hb := (mem_filter.mp hv).2
      change before (closedWithin G C v) (orderRank π) v ≤ 1
      omega
    apply (card_le_one.mp hcount)
    · exact mem_filter.mpr ⟨mem_insert_of_mem
        (mem_filter.mpr ⟨(mem_filter.mp hx).1, hvx⟩), hrx⟩
    · exact mem_filter.mpr ⟨mem_insert_of_mem
        (mem_filter.mpr ⟨(mem_filter.mp hy).1, hvy⟩), hry⟩
  have hexpect : (∑ σ : Orders V, W σ) =
      (Fintype.card (Orders V) : ℝ) *
        ∑ v ∈ C, w v * probability (degreeIn G C v) := by
    calc
      (∑ σ : Orders V, W σ) = ∑ v ∈ C, ∑ σ : Orders V,
          if before (closedWithin G C v) (orderRank σ) v < 2 then w v else 0 := by
        simp only [W, F, sum_filter]
        rw [sum_comm]
      _ = ∑ v ∈ C, w v * hits (closedWithin G C v) v := by
        apply sum_congr rfl
        intro v hv
        unfold hits
        rw [mul_sum]
        apply sum_congr rfl
        intro σ hσ
        split_ifs <;> ring
      _ = _ := by
        simp_rw [hits_closedWithin]
        rw [mul_sum]
        apply sum_congr rfl
        intro v hv
        ring
  have hupper : (∑ σ : Orders V, W σ) ≤ (Fintype.card (Orders V) : ℝ) * W π := by
    calc
      (∑ σ : Orders V, W σ) ≤ ∑ _σ : Orders V, W π := sum_le_sum hmax
      _ = _ := by simp
  have hpos : (0 : ℝ) < Fintype.card (Orders V) := by
    exact_mod_cast Fintype.card_pos
  refine ⟨orderRank π, orderRank_injective π, F π, filter_subset _ _, hcert, ?_⟩
  rw [hexpect] at hupper
  exact (mul_le_mul_iff_right₀ hpos).mp hupper

end ForestBipartite
