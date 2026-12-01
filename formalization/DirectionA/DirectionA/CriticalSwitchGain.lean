import DirectionA.CriticalBadCoreBudget

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The integral identity only needs k+2<=d, including the critical degree. -/
theorem switchIntegral_formula_of_threshold (d k : ℕ) (hd : k+2 ≤ d) :
    switchIntegral d k =
      (((k:ℝ)+1)*((d:ℝ)-k-1)+(k:ℝ)*((d:ℝ)-k)) /
        (((d:ℝ)-1)*d*((d:ℝ)+1)) := by
  have hd2 : 2 ≤ d := by omega
  have hcast : ((d-2:ℕ):ℝ) = (d:ℝ)-2 := Nat.cast_sub hd2
  have hden : (((d:ℝ)-2+1)*((d:ℝ)-2+2)*((d:ℝ)-2+3)) =
      (((d:ℝ)-1)*d*((d:ℝ)+1)) := by ring
  unfold switchIntegral
  rw [bernsteinMass_weighted_integral _ _ (by omega : k ≤ d-2)]
  by_cases hk : k = 0
  · rw [ite_eq_left hk,hk,hcast]
    push_cast
    rw [hden]
    ring
  · rw [ite_eq_right hk,bernsteinMass_weighted_integral _ _ (by omega : k-1 ≤ d-2),hcast,
      Nat.cast_sub (by omega : 1 ≤ k)]
    push_cast
    rw [hden]
    ring

theorem critical_switchIntegral (k : ℕ) (hk : 1 ≤ k) :
    switchIntegral (2*k+1) k = 1/(2*(2*(k:ℝ)+1)) := by
  rw [switchIntegral_formula_of_threshold _ _ (by omega)]
  have hkR : (1:ℝ) ≤ k := by exact_mod_cast hk
  push_cast
  field_simp
  <;> ring

theorem critical_graph_gain_one_side (G : SimpleGraph V) (C : Finset V) (k : ℕ)
    (hk : 1 ≤ k) (w : V → ℝ) {u v x : V} (hu : u ∈ C) (hv : v ∈ C)
    (hAdj : G.Adj u v) (hdu : degreeIn G C u = 2*k+1) (hdv : degreeIn G C v = 2*k+1)
    (hwu : w u = 1) (hx : x ∈ (neighbors G C u).erase v)
    (hx' : x ∉ (neighbors G C v).erase u) :
    1/(4*(2*(k:ℝ)+1)^2) ≤
      graphPrefixIntegral G C k w u v / ((swapBlock G C u v).card:ℝ) := by
  have hi := graph_prefix_integral_lower_one_side G C k w hv hAdj hx hx' (by rw [hwu]; norm_num)
  rw [hwu,hdu,critical_switchIntegral k hk,one_mul] at hi
  have hr := swapBlock_card_bound G C hu hv hAdj
  rw [hdu,hdv] at hr
  have hrN : (swapBlock G C u v).card ≤ 2*(2*k+1) := by omega
  have hrR : ((swapBlock G C u v).card:ℝ) ≤ 2*(2*(k:ℝ)+1) := by exact_mod_cast hrN
  have hrpos : (0:ℝ) < (swapBlock G C u v).card := by
    exact_mod_cast card_pos.mpr ⟨u,mem_insert_self _ _⟩
  apply (le_div_iff₀ hrpos).mpr
  have hh := mul_le_mul_of_nonneg_left hrR (by positivity : 0 ≤ 1/(4*(2*(k:ℝ)+1)^2))
  have he : (1/(4*(2*(k:ℝ)+1)^2))*(2*(2*(k:ℝ)+1)) = 1/(2*(2*(k:ℝ)+1)) := by
    field_simp
    <;> ring
  rw [he] at hh
  exact hh.trans hi

theorem critical_nontwin_graph_gain (G : SimpleGraph V) (C : Finset V) (k : ℕ)
    (hk : 1 ≤ k) (w : V → ℝ) {u v : V} (hu : u ∈ C) (hv : v ∈ C)
    (hAdj : G.Adj u v) (hdu : degreeIn G C u = 2*k+1) (hdv : degreeIn G C v = 2*k+1)
    (hwu : w u = 1) (hwv : w v = 1)
    (hne : closedWithin G C u ≠ closedWithin G C v) :
    1/(4*(2*(k:ℝ)+1)^2) ≤
      graphPrefixIntegral G C k w u v / ((swapBlock G C u v).card:ℝ) := by
  classical
  let A := (neighbors G C u).erase v
  let B := (neighbors G C v).erase u
  have hvN : v ∈ neighbors G C u := mem_filter.mpr ⟨hv,hAdj⟩
  have huN : u ∈ neighbors G C v := mem_filter.mpr ⟨hu,hAdj.symm⟩
  have hAB : A ≠ B := by
    intro he
    apply hne
    unfold closedWithin
    rw [← insert_erase hvN,← insert_erase huN]
    change insert u (insert v A) = insert v (insert u B)
    rw [he,insert_comm]
  by_cases hsub : A ⊆ B
  · have hn : ¬ B ⊆ A := fun hh => hAB (Subset.antisymm hsub hh)
    obtain ⟨x,hx,hx'⟩ : ∃ x ∈ B, x ∉ A := by
      by_contra hh
      push Not at hh
      exact hn hh
    rw [graph_integral_gain_comm G C k w hAdj.ne]
    exact critical_graph_gain_one_side G C k hk w hv hu hAdj.symm hdv hdu hwv hx hx'
  · obtain ⟨x,hx,hx'⟩ : ∃ x ∈ A, x ∉ B := by
      by_contra hh
      push Not at hh
      exact hsub hh
    exact critical_graph_gain_one_side G C k hk w hu hv hAdj hdu hdv hwu hx hx'

end DirectionA
