import ForestBipartite.WeightedForest
import ForestBipartite.Completion

namespace ForestBipartite
open Finset
open scoped BigOperators

noncomputable def candidate (Δ a : ℕ) : ℝ :=
  (2 + (a : ℝ) * ((Δ : ℝ) - a - 1)) / (((Δ : ℝ) - a + 1) * ((a : ℝ) + 1))

noncomputable def candidates (Δ : ℕ) : Finset ℝ := by
  classical
  exact insert (1 / 2) ((Icc 1 (Δ - 2)).image (candidate Δ))

noncomputable def constant (Δ : ℕ) : ℝ :=
  by classical exact (candidates Δ).max' ⟨1 / 2, mem_insert_self _ _⟩

theorem half_le_constant (Δ : ℕ) : (1 : ℝ) / 2 ≤ constant Δ := by
  classical
  exact (candidates Δ).le_max' _ (mem_insert_self _ _)

theorem candidate_le_constant (Δ a : ℕ) (ha : a ∈ Icc 1 (Δ - 2)) :
    candidate Δ a ≤ constant Δ := by
  classical
  exact (candidates Δ).le_max' _ (mem_insert_of_mem (mem_image_of_mem _ ha))

theorem candidate_one (Δ : ℕ) (hΔ : 1 ≤ Δ) : candidate Δ 1 = (1 : ℝ) / 2 := by
  have hd : (Δ : ℝ) ≠ 0 := by exact_mod_cast (by omega : Δ ≠ 0)
  unfold candidate
  push_cast
  field_simp [hd]
  ring

theorem exists_optimal (Δ : ℕ) (hΔ : 4 ≤ Δ) :
    ∃ a ∈ Icc 1 (Δ - 2), candidate Δ a = constant Δ := by
  classical
  have hm := (candidates Δ).max'_mem ⟨1 / 2, mem_insert_self _ _⟩
  rcases mem_insert.mp hm with hh | hh
  · refine ⟨1, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rw [candidate_one Δ (by omega)]
    exact hh.symm
  · obtain ⟨a, ha, heq⟩ := mem_image.mp hh
    exact ⟨a, ha, heq⟩

theorem probability_small (d : ℕ) (hd : d ≤ 1) : probability d = 1 := by
  have h : d = 0 ∨ d = 1 := by omega
  rcases h with rfl | rfl <;> norm_num [probability]

theorem probability_large (d : ℕ) (hd : 2 ≤ d) :
    probability d = 2 / (d + 1 : ℝ) := by
  have h : min 2 (d + 1) = 2 := Nat.min_eq_left (by omega)
  simp [probability, h]

theorem local_budget (Δ a d : ℕ) (ha : 1 ≤ a) (hdeg : d + a ≤ Δ) :
    (a : ℝ) - probability d * ((a : ℝ) - 1) ≤ constant Δ * ((a : ℝ) + 1) := by
  by_cases hd : d ≤ 1
  · rw [probability_small d hd]
    have hC := half_le_constant Δ
    have har : (1 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith
  · have hd' : 2 ≤ d := by omega
    have haΔ : a ≤ Δ - 2 := by omega
    have hamin : a ∈ Icc 1 (Δ - 2) := mem_Icc.mpr ⟨ha, haΔ⟩
    have hCa := candidate_le_constant Δ a hamin
    have har : (1 : ℝ) ≤ a := by exact_mod_cast ha
    have hdr : (d : ℝ) + a ≤ Δ := by exact_mod_cast hdeg
    have hden : 0 < (Δ : ℝ) - a + 1 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd'
      linarith
    have hdpos : 0 < (d : ℝ) + 1 := by positivity
    have hp : 2 / ((Δ : ℝ) - a + 1) ≤ probability d := by
      rw [probability_large d hd']
      exact div_le_div_of_nonneg_left (by norm_num) hdpos (by linarith)
    have hprod := mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ (a : ℝ) - 1)
    have hid : (a : ℝ) - 2 / ((Δ : ℝ) - a + 1) * ((a : ℝ) - 1) =
        candidate Δ a * ((a : ℝ) + 1) := by
      unfold candidate
      field_simp
      ring
    have hlast := mul_le_mul_of_nonneg_right hCa (by positivity : 0 ≤ (a : ℝ) + 1)
    linarith

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Paper Proposition 4.1: the upper bound is unconditional for every finite
isolate-free graph, and produces a forest dominating set. -/
theorem forest_upper_bound (G : SimpleGraph V) (Δ : ℕ)
    (hno : NoIsolates G) (hΔ : MaxDegreeLE G Δ) :
    ∃ D : Finset V, ForestDominating G D ∧
      (D.card : ℝ) ≤ constant Δ * Fintype.card V := by
  classical
  obtain ⟨K⟩ := exists_allocation G hno
  let w : V → ℝ := fun v => (K.part v).card - (1 : ℝ)
  obtain ⟨rank, hinj, F, hFC, hF, hweight⟩ := weighted_forest G K.C w
  obtain ⟨A, hFA, hAC, hA, hdom⟩ := extend_oneEarlier G rank K.C F hFC hF
  have hnonneg : ∀ v ∈ K.C, 0 ≤ w v := by
    intro v hv
    have hp : 1 ≤ (K.part v).card := card_pos.mpr (K.part_nonempty v hv)
    dsimp [w]
    have hpr : (1 : ℝ) ≤ (K.part v).card := by exact_mod_cast hp
    linarith
  have hWA : (∑ v ∈ F, w v) ≤ ∑ v ∈ A, w v :=
    sum_le_sum_of_subset_of_nonneg hFA (fun v hv _ => hnonneg v (hAC hv))
  obtain ⟨D, hD, hcard⟩ := complete_core K rank hinj A hAC hA hdom
  have hQ : (K.Q.card : ℝ) = ∑ v ∈ K.C, ((K.part v).card : ℝ) := by
    exact_mod_cast K.sum_parts.symm
  have hV : (Fintype.card V : ℝ) =
      ∑ v ∈ K.C, ((K.part v).card + (1 : ℝ)) := by
    exact_mod_cast K.vertex_count
  refine ⟨D, hD, ?_⟩
  calc
    (D.card : ℝ) ≤ ∑ v ∈ K.C,
        ((K.part v).card - probability (degreeIn G K.C v) * ((K.part v).card - (1 : ℝ))) := by
      rw [sum_sub_distrib, ← hQ]
      have hweight' : (∑ v ∈ K.C, probability (degreeIn G K.C v) * w v) ≤
          ∑ v ∈ A, w v := by
        simpa only [mul_comm] using hweight.trans hWA
      dsimp [w] at hweight'
      linarith
    _ ≤ ∑ v ∈ K.C, constant Δ * ((K.part v).card + (1 : ℝ)) := by
      apply sum_le_sum
      intro v hv
      exact local_budget Δ (K.part v).card (degreeIn G K.C v)
        (card_pos.mpr (K.part_nonempty v hv)) (K.local_degree_bound Δ hΔ v hv)
    _ = constant Δ * Fintype.card V := by rw [← mul_sum, ← hV]

end ForestBipartite
