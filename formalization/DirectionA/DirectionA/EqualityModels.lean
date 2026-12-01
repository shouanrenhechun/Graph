import DirectionA.AllParameters
import DirectionA.SingleLeaf

namespace DirectionA
open Finset ForestBipartite DominationTransfer

/-- Every optimal parameter gives an actual zero-deficit corona, rather
than only a numerical candidate value. -/
theorem optimal_corona_equality (Δ k a : ℕ) (hlarge : 2 * k + 4 ≤ Δ)
    (ha : a ∈ optimalParameters Δ k) :
    deficit (corona (Δ - a + 1) a) Δ k = 0 := by
  have hab := optimal_parameter_bounds Δ k a hlarge ha
  obtain ⟨haI, hopt⟩ := (mem_optimalParameters _ _ _).mp ha
  have hm : k + 1 ≤ Δ - a + 1 := by omega
  have hγ : gammaK (corona (Δ - a + 1) a) k =
      k + 1 + a * ((Δ - a + 1) - k - 1) :=
    corona_gamma _ a k hm (by omega) _ (fun _ h => h)
      (fun _ h => degenerate_cliqueBound h) (exists_degenerate_dominating _ k)
  have hcast : ((Δ - a + 1 : ℕ) : ℝ) = (Δ : ℝ) - a + 1 := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]
    norm_num
  have hsub : (((Δ - a + 1) - k - 1 : ℕ) : ℝ) = (Δ : ℝ) - a - k := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast
    rw [Nat.cast_sub (by omega : a ≤ Δ)]
    ring
  have hden : (((Δ : ℝ) - a + 1) * ((a : ℝ) + 1)) ≠ 0 := by
    have hn : (a : ℝ) + 2 * k + 2 ≤ Δ := by exact_mod_cast hab.2
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    apply mul_ne_zero (by linarith) (by positivity)
  unfold deficit
  rw [hγ, corona_order]
  push_cast
  rw [Nat.cast_sub (by omega : a ≤ Δ), hsub, ← hopt]
  unfold DominationTransfer.candidate
  field_simp [(mul_ne_zero_iff.mp hden).1, (mul_ne_zero_iff.mp hden).2]
  ring

theorem optimal_corona_all_sets (Δ k a : ℕ) (hlarge : 2 * k + 4 ≤ Δ)
    (ha : a ∈ optimalParameters Δ k) (D : Finset (CoronaVertex (Δ - a + 1) a)) :
    (Dominates (corona (Δ - a + 1) a) D ∧ DegenerateOn (corona (Δ - a + 1) a) k D ∧
      D.card = gammaK (corona (Δ - a + 1) a) k) ↔ D ∈ optimumSets (Δ - a + 1) a k := by
  have hab := optimal_parameter_bounds Δ k a hlarge ha
  rw [mem_optimumSets]
  exact corona_all_optima _ a k (by omega) hab.1 _ (fun _ h => h)
    (fun _ h => degenerate_cliqueBound h) (exists_degenerate_dominating _ k) D

noncomputable def actualCoronaOptima (m a k : ℕ) : Finset (Finset (CoronaVertex m a)) := by
  classical
  exact univ.powerset.filter fun D : Finset (CoronaVertex m a) =>
      Dominates (corona m a) D ∧ DegenerateOn (corona m a) k D ∧
        D.card = gammaK (corona m a) k

theorem number_of_actual_corona_optima (m a k : ℕ) (hm : k + 1 ≤ m) (ha : 2 ≤ a) :
    (actualCoronaOptima m a k).card = Nat.choose m (k + 1) := by
  classical
  unfold actualCoronaOptima
  have he : (univ.powerset.filter fun D : Finset (CoronaVertex m a) =>
      Dominates (corona m a) D ∧ DegenerateOn (corona m a) k D ∧
        D.card = gammaK (corona m a) k) = optimumSets m a k := by
    ext D
    simp only [mem_filter, mem_powerset, subset_univ, true_and, mem_optimumSets]
    exact corona_all_optima m a k hm ha _ (fun _ h => h)
      (fun _ h => degenerate_cliqueBound h) (exists_degenerate_dominating _ k) D
  rw [he, number_of_optimum_sets]

end DirectionA
