import DominationTransfer.Optimization

namespace DirectionA
open Finset ForestBipartite DominationTransfer

noncomputable def optimalParameters (Δ k : ℕ) : Finset ℕ := by
  classical exact (Icc 1 (Δ - k - 1)).filter fun a => candidate Δ k a = constant Δ k

theorem mem_optimalParameters (Δ k a : ℕ) :
    a ∈ optimalParameters Δ k ↔ a ∈ Icc 1 (Δ - k - 1) ∧
      candidate Δ k a = constant Δ k := by
  classical exact mem_filter

theorem constant_gt_half (Δ k : ℕ) (hΔ : 2 * k + 4 ≤ Δ) :
    (1 : ℝ) / 2 < constant Δ k := by
  have h := half_le_constant Δ k
  have hn : constant Δ k ≠ (1 : ℝ) / 2 := fun he => by
    have hh := (half_threshold Δ k).mp he
    omega
  exact lt_of_le_of_ne h (Ne.symm hn)

theorem optimalParameters_nonempty (Δ k : ℕ) (hΔ : 2 * k + 4 ≤ Δ) :
    (optimalParameters Δ k).Nonempty := by
  refine ⟨optimalParameter Δ k, (mem_optimalParameters _ _ _).mpr ?_⟩
  exact ⟨optimalParameter_bounds Δ k hΔ, (constant_closed_form Δ k hΔ).symm⟩

/-- Every maximizing corona has at least two leaves per core and at least
two more core vertices than a feasible selection needs. -/
theorem optimal_parameter_bounds (Δ k a : ℕ) (hΔ : 2 * k + 4 ≤ Δ)
    (ha : a ∈ optimalParameters Δ k) : 2 ≤ a ∧ a + 2 * k + 2 ≤ Δ := by
  obtain ⟨haI, he⟩ := (mem_optimalParameters _ _ _).mp ha
  have ha1 := (mem_Icc.mp haI).1
  have hsum : a + k + 1 ≤ Δ := by have hh := (mem_Icc.mp haI).2; omega
  have hr : (a : ℝ) + k + 1 ≤ Δ := by exact_mod_cast hsum
  have hden : 0 < 2 * (((Δ : ℝ) - a + 1) * ((a : ℝ) + 1)) := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    apply mul_pos (by norm_num) (mul_pos (by linarith) (by positivity))
  have hd := candidate_half_difference Δ k a haI
  rw [he] at hd
  have hp : 0 < ((a : ℝ) - 1) * ((Δ : ℝ) - 2 * k - 1 - a) := by
    exact (div_pos_iff_of_pos_right hden).mp (hd ▸ sub_pos.mpr (constant_gt_half Δ k hΔ))
  have ha2 : 2 ≤ a := by
    by_contra hn
    have hae : a = 1 := by omega
    simp [hae] at hp
  have har : (2 : ℝ) ≤ a := by exact_mod_cast ha2
  have hpos : 0 < (Δ : ℝ) - 2 * k - 1 - a := by nlinarith
  have hh : a + 2 * k + 1 < Δ := by exact_mod_cast (by linarith : (a : ℝ) + 2 * k + 1 < Δ)
  exact ⟨ha2, by omega⟩

noncomputable def localLoss (Δ k a d : ℕ) : ℝ :=
  constant Δ k * ((a : ℝ) + 1) - a +
    selectionProbability k d * ((a : ℝ) - 1)

theorem localLoss_nonneg (Δ k a d : ℕ) (ha : 1 ≤ a) (hd : d + a ≤ Δ) :
    0 ≤ localLoss Δ k a d := by
  have h := local_budget Δ k a d ha hd
  unfold localLoss
  linarith

/-- Exact zero-loss types in the strictly-above-half regime. -/
theorem localLoss_eq_zero_iff (Δ k a d : ℕ) (hΔ : 2 * k + 4 ≤ Δ)
    (ha : 1 ≤ a) (hd : d + a ≤ Δ) :
    localLoss Δ k a d = 0 ↔ a ∈ optimalParameters Δ k ∧ d + a = Δ := by
  have hC := constant_gt_half Δ k hΔ
  have har : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hdr : (d : ℝ) + a ≤ Δ := by exact_mod_cast hd
  constructor
  · intro hz
    have hze : constant Δ k * ((a : ℝ) + 1) - a +
        selectionProbability k d * ((a : ℝ) - 1) = 0 := hz
    have ha2 : 2 ≤ a := by
      by_contra hn
      have hae : a = 1 := by omega
      rw [hae] at hze
      norm_num at hze
      linarith
    have hdlarge : k + 1 ≤ d := by
      by_contra hn
      rw [probability_small k d (by omega)] at hze
      nlinarith
    have hI : a ∈ Icc 1 (Δ - k - 1) := mem_Icc.mpr ⟨ha, by omega⟩
    have hc := candidate_le_constant Δ k a hI
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hden : 0 < (Δ : ℝ) - a + 1 := by linarith
    have hdpos : 0 < (d : ℝ) + 1 := by positivity
    have hid : candidate Δ k a * ((a : ℝ) + 1) =
        (a : ℝ) - ((k : ℝ) + 1) / ((Δ : ℝ) - a + 1) * ((a : ℝ) - 1) := by
      unfold DominationTransfer.candidate
      field_simp
      ring
    have hmul := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (a : ℝ) + 1)
    rw [hid] at hmul
    rw [probability_large k d (by omega)] at hze
    have hprob : ((k : ℝ) + 1) / ((d : ℝ) + 1) ≤
        ((k : ℝ) + 1) / ((Δ : ℝ) - a + 1) := by
      have haa : (2 : ℝ) ≤ a := by exact_mod_cast ha2
      nlinarith
    have hcross := (div_le_div_iff₀ hdpos hden).mp hprob
    have hsat : (d : ℝ) + a = Δ := by nlinarith
    have hs : d + a = Δ := by exact_mod_cast hsat
    have heq : candidate Δ k a = constant Δ k := by
      have he : (d : ℝ) + 1 = (Δ : ℝ) - a + 1 := by linarith
      rw [he] at hze
      nlinarith
    exact ⟨(mem_optimalParameters _ _ _).mpr ⟨hI, heq⟩, hs⟩
  · rintro ⟨haopt, hs⟩
    obtain ⟨hI, heq⟩ := (mem_optimalParameters _ _ _).mp haopt
    have hdi : k + 1 ≤ d := by have hh := (mem_Icc.mp hI).2; omega
    have hsr : (d : ℝ) + a = Δ := by exact_mod_cast hs
    have hden : (Δ : ℝ) - a + 1 ≠ 0 := by
      have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
      linarith
    unfold localLoss
    rw [← heq, probability_large k d (by omega)]
    have he : (d : ℝ) + 1 = (Δ : ℝ) - a + 1 := by linarith
    rw [he]
    unfold DominationTransfer.candidate
    field_simp
    ring

end DirectionA
