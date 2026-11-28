import DominationTransfer.Selection
import DominationTransfer.Transfer

namespace DominationTransfer
open Finset ForestBipartite
open scoped BigOperators

noncomputable def candidate (Δ k a : ℕ) : ℝ :=
  ((k : ℝ) + 1 + (a : ℝ) * ((Δ : ℝ) - a - k)) /
    (((Δ : ℝ) - a + 1) * ((a : ℝ) + 1))

noncomputable def candidates (Δ k : ℕ) : Finset ℝ := by
  classical exact insert (1 / 2) ((Icc 1 (Δ - k - 1)).image (candidate Δ k))

noncomputable def constant (Δ k : ℕ) : ℝ := by
  classical exact (candidates Δ k).max' ⟨1 / 2, mem_insert_self _ _⟩

theorem half_le_constant (Δ k : ℕ) : (1 : ℝ) / 2 ≤ constant Δ k := by
  classical exact (candidates Δ k).le_max' _ (mem_insert_self _ _)

theorem candidate_le_constant (Δ k a : ℕ) (ha : a ∈ Icc 1 (Δ - k - 1)) :
    candidate Δ k a ≤ constant Δ k := by
  classical exact (candidates Δ k).le_max' _ (mem_insert_of_mem (mem_image_of_mem _ ha))

theorem constant_attained_or_half (Δ k : ℕ) : constant Δ k = (1 : ℝ) / 2 ∨
    ∃ a ∈ Icc 1 (Δ - k - 1), candidate Δ k a = constant Δ k := by
  classical
  have hm := (candidates Δ k).max'_mem ⟨1 / 2, mem_insert_self _ _⟩
  rcases mem_insert.mp hm with hh | hh
  · exact Or.inl hh
  · obtain ⟨a, ha, he⟩ := mem_image.mp hh
    exact Or.inr ⟨a, ha, he⟩

theorem probability_small (k d : ℕ) (hd : d ≤ k) : selectionProbability k d = 1 := by
  unfold selectionProbability
  rw [Nat.min_eq_right (by omega)]
  have hp : (0 : ℝ) < d + 1 := by positivity
  push_cast
  exact div_self hp.ne'

theorem probability_large (k d : ℕ) (hd : k ≤ d) :
    selectionProbability k d = ((k : ℝ) + 1) / (d + 1 : ℝ) := by
  unfold selectionProbability
  rw [Nat.min_eq_left (by omega)]
  push_cast
  rfl

theorem local_budget (Δ k a d : ℕ) (ha : 1 ≤ a) (hdeg : d + a ≤ Δ) :
    (a : ℝ) - selectionProbability k d * ((a : ℝ) - 1) ≤
      constant Δ k * ((a : ℝ) + 1) := by
  by_cases hd : d ≤ k
  · rw [probability_small k d hd]
    have hC := half_le_constant Δ k
    have har : (1 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith
  · have hd' : k + 1 ≤ d := by omega
    have hamin : a ∈ Icc 1 (Δ - k - 1) := mem_Icc.mpr ⟨ha, by omega⟩
    have hCa := candidate_le_constant Δ k a hamin
    have har : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hdr : (d : ℝ) + a ≤ Δ := by exact_mod_cast hdeg
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hden : 0 < (Δ : ℝ) - a + 1 := by linarith
    have hdpos : 0 < (d : ℝ) + 1 := by positivity
    have hp : ((k : ℝ) + 1) / ((Δ : ℝ) - a + 1) ≤ selectionProbability k d := by
      rw [probability_large k d (by omega)]
      exact div_le_div_of_nonneg_left (by positivity) hdpos (by linarith)
    have hprod := mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ (a : ℝ) - 1)
    have hid : (a : ℝ) - ((k : ℝ) + 1) / ((Δ : ℝ) - a + 1) * ((a : ℝ) - 1) =
        candidate Δ k a * ((a : ℝ) + 1) := by
      unfold candidate
      field_simp
      ring
    have hlast := mul_le_mul_of_nonneg_right hCa (by positivity : 0 ≤ (a : ℝ) + 1)
    linarith

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The full constructive upper bound for arbitrary k and arbitrary graph order. -/
theorem degenerate_upper_bound (G : SimpleGraph V) (Δ k : ℕ)
    (hno : NoIsolates G) (hΔ : MaxDegreeLE G Δ) :
    ∃ D : Finset V, Dominates G D ∧ DegenerateOn G k D ∧
      (D.card : ℝ) ≤ constant Δ k * Fintype.card V := by
  classical
  obtain ⟨K⟩ := exists_allocation G hno
  let w : V → ℝ := fun v => (K.part v).card - (1 : ℝ)
  obtain ⟨F, hFC, hF, hweight⟩ := weighted_degenerate G K.C k w
  obtain ⟨D, hD, hPD, hcard⟩ := transfer_selection K (DegenerateOn G k)
    (degenerate_closed G k) F hFC hF
  have hQ : (K.Q.card : ℝ) = ∑ v ∈ K.C, ((K.part v).card : ℝ) := by
    exact_mod_cast K.sum_parts.symm
  have hV : (Fintype.card V : ℝ) =
      ∑ v ∈ K.C, ((K.part v).card + (1 : ℝ)) := by
    exact_mod_cast K.vertex_count
  refine ⟨D, hD, hPD, ?_⟩
  calc
    (D.card : ℝ) ≤ ∑ v ∈ K.C,
        ((K.part v).card - selectionProbability k (degreeIn G K.C v) * ((K.part v).card - (1 : ℝ))) := by
      rw [sum_sub_distrib, ← hQ]
      have hw : (∑ v ∈ K.C, selectionProbability k (degreeIn G K.C v) * w v) ≤
          ∑ v ∈ F, w v := by simpa only [mul_comm] using hweight
      dsimp [w] at hw
      linarith
    _ ≤ ∑ v ∈ K.C, constant Δ k * ((K.part v).card + (1 : ℝ)) := by
      apply sum_le_sum
      intro v hv
      exact local_budget Δ k (K.part v).card (degreeIn G K.C v)
        (card_pos.mpr (K.part_nonempty v hv)) (K.local_degree_bound Δ hΔ v hv)
    _ = constant Δ k * Fintype.card V := by rw [← mul_sum, ← hV]

theorem candidate_half_difference (Δ k a : ℕ) (ha : a ∈ Icc 1 (Δ - k - 1)) :
    candidate Δ k a - 1 / 2 =
      (((a : ℝ) - 1) * ((Δ : ℝ) - 2 * k - 1 - a)) /
        (2 * (((Δ : ℝ) - a + 1) * ((a : ℝ) + 1))) := by
  have han : a + k + 1 ≤ Δ := by have hh := mem_Icc.mp ha; omega
  have har : (a : ℝ) + k + 1 ≤ Δ := by exact_mod_cast han
  have h₁ : (Δ : ℝ) - a + 1 ≠ 0 := by
    have h : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  have h₂ : (a : ℝ) + 1 ≠ 0 := by positivity
  unfold candidate
  field_simp [h₁, h₂]
  ring

/-- The paper's exact half threshold, for all nonnegative integer parameters. -/
theorem half_threshold (Δ k : ℕ) : constant Δ k = (1 : ℝ) / 2 ↔ Δ ≤ 2 * k + 3 := by
  classical
  by_cases hΔ : Δ ≤ 2 * k + 3
  · refine ⟨fun _ => hΔ, fun _ => le_antisymm ?_ (half_le_constant Δ k)⟩
    apply Finset.max'_le
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact le_rfl
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hx
      have ha1 : 1 ≤ a := (mem_Icc.mp ha).1
      have hid := candidate_half_difference Δ k a ha
      by_cases haeq : a = 1
      · subst a
        norm_num at hid
        linarith
      · have har : (2 : ℝ) ≤ a := by exact_mod_cast (by omega : 2 ≤ a)
        have hdr : (Δ : ℝ) ≤ 2 * k + 3 := by exact_mod_cast hΔ
        have hp : ((a : ℝ) - 1) * ((Δ : ℝ) - 2 * k - 1 - a) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        have hden : 0 ≤ 2 * (((Δ : ℝ) - a + 1) * ((a : ℝ) + 1)) := by
          have hn : a + k + 1 ≤ Δ := by have hh := (mem_Icc.mp ha).2; omega
          have hr : (a : ℝ) + k + 1 ≤ Δ := by exact_mod_cast hn
          have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
          apply mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by positivity))
        have hf := div_nonpos_of_nonpos_of_nonneg hp hden
        linarith
  · have ha : 2 ∈ Icc 1 (Δ - k - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
    have hid := candidate_half_difference Δ k 2 ha
    have hnum : 0 < ((2 : ℝ) - 1) * ((Δ : ℝ) - 2 * k - 1 - 2) := by
      have hr : (2 : ℝ) * k + 4 ≤ Δ := by exact_mod_cast (by omega : 2 * k + 4 ≤ Δ)
      nlinarith
    have hden : 0 < 2 * (((Δ : ℝ) - 2 + 1) * ((2 : ℝ) + 1)) := by
      have hr : (4 : ℝ) ≤ Δ := by exact_mod_cast (by omega : 4 ≤ Δ)
      nlinarith
    have hc := candidate_le_constant Δ k 2 ha
    have hf := div_pos hnum hden
    constructor
    · intro he
      rw [he] at hc
      linarith
    · exact fun hh => (hΔ hh).elim

end DominationTransfer
