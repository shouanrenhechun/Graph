import DirectionA.CanonicalGainPattern
import DirectionA.OptimizedStability

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators

/-- All optimal endpoint types and allowed common-neighbor counts, excluding
the true-twin pattern. The set does not depend on an input graph. -/
noncomputable def exactGainPatterns (Δ k : ℕ) : Finset (ℕ × ℕ × ℕ) := by
  classical exact (optimalParameters Δ k ×ˢ (optimalParameters Δ k ×ˢ range (Δ + 1))).filter fun p =>
    p.2.2 ≤ Δ - p.1 - 1 ∧ p.2.2 ≤ Δ - p.2.1 - 1 ∧
      (p.2.2 < Δ - p.1 - 1 ∨ p.2.2 < Δ - p.2.1 - 1)

theorem mem_exactGainPatterns (Δ k a b c : ℕ) :
    (a, b, c) ∈ exactGainPatterns Δ k ↔
      a ∈ optimalParameters Δ k ∧ b ∈ optimalParameters Δ k ∧
        c ≤ Δ - a - 1 ∧ c ≤ Δ - b - 1 ∧ (c < Δ - a - 1 ∨ c < Δ - b - 1) := by
  classical
  constructor
  · intro h
    obtain ⟨hp, hc, hd, hn⟩ := mem_filter.mp h
    obtain ⟨ha, hbc⟩ := mem_product.mp hp
    obtain ⟨hb, _⟩ := mem_product.mp hbc
    exact ⟨ha, hb, hc, hd, hn⟩
  · rintro ⟨ha, hb, hc, hd, hn⟩
    have hcr : c < Δ + 1 := by omega
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha, mem_product.mpr ⟨hb, mem_range.mpr hcr⟩⟩, hc, hd, hn⟩

theorem exactGainPatterns_nonempty (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) :
    (exactGainPatterns Δ k).Nonempty := by
  have ha := minimum_optimal_parameter Δ k hlarge
  have hb := optimal_parameter_bounds Δ k _ hlarge ha
  refine ⟨(optimalParameter Δ k, optimalParameter Δ k, 0), (mem_exactGainPatterns _ _ _ _ _).mpr ?_⟩
  exact ⟨ha, ha, by omega, by omega, Or.inl (by omega)⟩

noncomputable def exactPatternGain (Δ k a b c : ℕ) : ℝ :=
  jointPatternGain c (Δ - a - 1 - c) (Δ - b - 1 - c) k ((a : ℝ) - 1) ((b : ℝ) - 1)

theorem exactPatternGain_uniform_lower (Δ k a b c : ℕ) (hlarge : 2 * k + 4 ≤ Δ)
    (hp : (a, b, c) ∈ exactGainPatterns Δ k) :
    uniformSwitchCoefficient (goodDegreeBound Δ k) k (goodWeightFloor Δ k) ≤ exactPatternGain Δ k a b c := by
  obtain ⟨ha, hb, hc, hd, hn⟩ := (mem_exactGainPatterns Δ k a b c).mp hp
  have haB := optimal_parameter_bounds Δ k a hlarge ha
  have hbB := optimal_parameter_bounds Δ k b hlarge hb
  have haMin : optimalParameter Δ k ≤ a := by
    rcases (all_optimal_parameters Δ k a hlarge).mp ha with h | ⟨h, _⟩ <;> omega
  have hbMin : optimalParameter Δ k ≤ b := by
    rcases (all_optimal_parameters Δ k b hlarge).mp hb with h | ⟨h, _⟩ <;> omega
  have hA : c + (Δ - a - 1 - c) + 1 = Δ - a := by omega
  have hB : c + (Δ - b - 1 - c) + 1 = Δ - b := by omega
  have hD := good_uniform_parameter_bounds Δ k hlarge
  have hwa : goodWeightFloor Δ k ≤ (a : ℝ) - 1 := by
    have hh : (optimalParameter Δ k : ℝ) ≤ a := by exact_mod_cast haMin
    dsimp [goodWeightFloor]; linarith
  have hwb : goodWeightFloor Δ k ≤ (b : ℝ) - 1 := by
    have hh : (optimalParameter Δ k : ℝ) ≤ b := by exact_mod_cast hbMin
    dsimp [goodWeightFloor]; linarith
  apply jointPatternGain_uniform_lower c (Δ - a - 1 - c) (Δ - b - 1 - c) k
    (goodDegreeBound Δ k) ((a : ℝ) - 1) ((b : ℝ) - 1) (goodWeightFloor Δ k)
  · omega
  · omega
  · dsimp [goodDegreeBound]; omega
  · dsimp [goodDegreeBound]; omega
  · dsimp [goodDegreeBound]; omega
  · omega
  · exact hD.2.2.1.le
  · exact hwa
  · exact hwb

/-- Paper lambda*: a minimum of exact gains over the complete nonempty
finite pattern domain, with positivity proved for every allowed pattern. -/
noncomputable def minimumExactGain (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) : ℝ :=
  ((exactGainPatterns Δ k).image (fun p => exactPatternGain Δ k p.1 p.2.1 p.2.2)).min'
    ((exactGainPatterns_nonempty Δ k hlarge).image _)

theorem minimumExactGain_mem (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) :
    ∃ a b c : ℕ, (a, b, c) ∈ exactGainPatterns Δ k ∧ exactPatternGain Δ k a b c = minimumExactGain Δ k hlarge := by
  classical
  have hm := Finset.min'_mem
    ((exactGainPatterns Δ k).image (fun p => exactPatternGain Δ k p.1 p.2.1 p.2.2))
    ((exactGainPatterns_nonempty Δ k hlarge).image _)
  obtain ⟨⟨a, b, c⟩, hp, he⟩ := mem_image.mp hm
  exact ⟨a, b, c, hp, he⟩

theorem minimumExactGain_lower (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) :
    uniformSwitchCoefficient (goodDegreeBound Δ k) k (goodWeightFloor Δ k) ≤ minimumExactGain Δ k hlarge := by
  obtain ⟨a, b, c, hp, he⟩ := minimumExactGain_mem Δ k hlarge
  rw [← he]
  exact exactPatternGain_uniform_lower Δ k a b c hlarge hp

theorem minimumExactGain_pos (Δ k : ℕ) (hlarge : 2 * k + 4 ≤ Δ) :
    0 < minimumExactGain Δ k hlarge := by
  have hd := good_uniform_parameter_bounds Δ k hlarge
  exact (uniformSwitchCoefficient_pos _ _ hd.1 hd.2.2.1).trans_le (minimumExactGain_lower Δ k hlarge)

theorem minimumExactGain_le (Δ k a b c : ℕ) (hlarge : 2 * k + 4 ≤ Δ)
    (hp : (a, b, c) ∈ exactGainPatterns Δ k) :
    minimumExactGain Δ k hlarge ≤ exactPatternGain Δ k a b c := by
  classical
  exact Finset.min'_le _ _ (mem_image.mpr ⟨(a, b, c), hp, rfl⟩)

end DirectionA
