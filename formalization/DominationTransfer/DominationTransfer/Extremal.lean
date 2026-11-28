import DominationTransfer.Corona
import ForestBipartite.Extremal

namespace DominationTransfer
open Finset ForestBipartite
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_degenerate_dominating (G : SimpleGraph V) (k : ℕ) :
    ∃ D : Finset V, Dominates G D ∧ DegenerateOn G k D := by
  classical
  obtain ⟨I, hI, hind, hdom⟩ := independent_completion G univ
  refine ⟨I, fun v hv => hdom v (mem_univ _) hv, ?_⟩
  have hh := degenerate_union_independent (degenerate_empty G k) hind (by simp)
  simpa using hh

theorem feasible_card (G : SimpleGraph V) (P : Finset V → Prop)
    (hf : ∃ D : Finset V, Dominates G D ∧ P D) :
    ∃ n : ℕ, ∃ D : Finset V, Dominates G D ∧ P D ∧ D.card = n := by
  obtain ⟨D, hD, hPD⟩ := hf
  exact ⟨D.card, D, hD, hPD, rfl⟩

/-- The actual minimum cardinality, on problems whose feasibility is proved.
There is no default finite value for an infeasible property. -/
noncomputable def gamma (G : SimpleGraph V) (P : Finset V → Prop)
    (hf : ∃ D : Finset V, Dominates G D ∧ P D) : ℕ := by
  classical exact Nat.find (feasible_card G P hf)

theorem gamma_spec (G : SimpleGraph V) (P : Finset V → Prop)
    (hf : ∃ D : Finset V, Dominates G D ∧ P D) :
    ∃ D : Finset V, Dominates G D ∧ P D ∧ D.card = gamma G P hf := by
  classical exact Nat.find_spec (feasible_card G P hf)

theorem gamma_le (G : SimpleGraph V) (P : Finset V → Prop)
    (hf : ∃ D : Finset V, Dominates G D ∧ P D) {D : Finset V}
    (hD : Dominates G D) (hPD : P D) : gamma G P hf ≤ D.card := by
  classical exact Nat.find_min' (feasible_card G P hf) ⟨D, hD, hPD, rfl⟩

abbrev PropertyFamily := (K : FiniteGraph) → Finset K.Vertex → Prop

def ContainsDegenerate (k : ℕ) (P : PropertyFamily) : Prop :=
  ∀ (K : FiniteGraph) (D : Finset K.Vertex), DegenerateOn K.graph k D → P K D

def ForbidsClique (k : ℕ) (P : PropertyFamily) : Prop :=
  ∀ (K : FiniteGraph) (D : Finset K.Vertex), P K D → CliqueBound K.graph k D

theorem property_feasible (k : ℕ) (P : PropertyFamily) (hL : ContainsDegenerate k P)
    (K : FiniteGraph) : ∃ D : Finset K.Vertex, Dominates K.graph D ∧ P K D := by
  obtain ⟨D, hD, hdeg⟩ := exists_degenerate_dominating K.graph k
  exact ⟨D, hD, hL K D hdeg⟩

noncomputable def gammaP (k : ℕ) (P : PropertyFamily) (hL : ContainsDegenerate k P)
    (K : FiniteGraph) : ℕ := gamma K.graph (P K) (property_feasible k P hL K)

noncomputable def cProperty (Δ k : ℕ) (P : PropertyFamily) (hL : ContainsDegenerate k P) : ℝ :=
  sSup (ratioSet Δ (gammaP k P hL))

def degenerateFamily (k : ℕ) : PropertyFamily := fun K => DegenerateOn K.graph k

noncomputable def cDegenerate (Δ k : ℕ) : ℝ :=
  cProperty Δ k (degenerateFamily k) (fun _ _ h => h)

theorem ratio_upper (Δ k : ℕ) (P : PropertyFamily) (hL : ContainsDegenerate k P)
    (K : FiniteGraph) (hK : Admissible Δ K) :
    (gammaP k P hL K : ℝ) / Fintype.card K.Vertex ≤ constant Δ k := by
  obtain ⟨D, hD, hdeg, hcard⟩ := degenerate_upper_bound K.graph Δ k hK.2.1 hK.2.2
  have hg : (gammaP k P hL K : ℝ) ≤ D.card := by
    exact_mod_cast gamma_le K.graph (P K) (property_feasible k P hL K) hD (hL K D hdeg)
  have hn : (0 : ℝ) < Fintype.card K.Vertex := by exact_mod_cast hK.1
  exact (div_le_iff₀ hn).mpr (hg.trans hcard)

theorem corona_gamma (m a k : ℕ) (hm : k + 1 ≤ m) (ha : 1 ≤ a)
    (P : Finset (CoronaVertex m a) → Prop)
    (hL : ∀ D, DegenerateOn (corona m a) k D → P D)
    (hU : ∀ D, P D → CliqueBound (corona m a) k D)
    (hf : ∃ D, Dominates (corona m a) D ∧ P D) :
    gamma (corona m a) P hf = k + 1 + a * (m - k - 1) := by
  obtain ⟨D, hD, hdeg, hc⟩ := corona_witness m a k hm
  have hupper := gamma_le (corona m a) P hf hD (hL D hdeg)
  obtain ⟨B, hB, hPB, hBc⟩ := gamma_spec (corona m a) P hf
  have hlower := corona_lower m a k hm ha hB (hU B hPB)
  omega

theorem leaf_corona_gamma (m k : ℕ) (P : Finset (CoronaVertex m 1) → Prop)
    (hL : ∀ D, DegenerateOn (corona m 1) k D → P D)
    (hf : ∃ D, Dominates (corona m 1) D ∧ P D) : gamma (corona m 1) P hf = m := by
  obtain ⟨D, hD, hdeg, hc⟩ := leaf_corona_witness m k
  have hupper := gamma_le (corona m 1) P hf hD (hL D hdeg)
  obtain ⟨B, hB, hPB, hBc⟩ := gamma_spec (corona m 1) P hf
  have hlower := leaf_corona_lower m hB
  omega

theorem exists_sharp_graph (Δ k : ℕ) (hΔ : 1 ≤ Δ)
    (P : PropertyFamily) (hL : ContainsDegenerate k P) (hU : ForbidsClique k P) :
    ∃ K : FiniteGraph, Admissible Δ K ∧
      (gammaP k P hL K : ℝ) / Fintype.card K.Vertex = constant Δ k ∧
      K.graph.Connected ∧ ∃ v, degreeIn K.graph univ v = Δ := by
  rcases constant_attained_or_half Δ k with hh | ⟨a, ha, hopt⟩
  · let K : FiniteGraph := ⟨CoronaVertex Δ 1, inferInstance, inferInstance, corona Δ 1⟩
    have hγ : gammaP k P hL K = Δ := leaf_corona_gamma Δ k (P K)
      (fun D hD => hL K D hD) (property_feasible k P hL K)
    have hdeg : MaxDegreeLE K.graph Δ := by
      rintro ⟨i, x⟩
      cases x with
      | none => rw [corona_core_degree]; omega
      | some j => rw [corona_leaf_degree]; omega
    have hK : Admissible Δ K := by
      refine ⟨?_, corona_no_isolates Δ 1 (by norm_num), hdeg⟩
      change 0 < Fintype.card (CoronaVertex Δ 1)
      rw [corona_order]
      positivity
    refine ⟨K, hK, ?_, corona_connected Δ 1 hΔ, ?_⟩
    · change (gammaP k P hL K : ℝ) / Fintype.card (CoronaVertex Δ 1) = _
      rw [hγ, corona_order, hh]
      have hd : (Δ : ℝ) ≠ 0 := by exact_mod_cast (by omega : Δ ≠ 0)
      push_cast
      field_simp [hd]
    · refine ⟨(⟨0, by omega⟩, none), ?_⟩
      rw [corona_core_degree]
      omega
  · obtain ⟨ha1, haΔ⟩ := mem_Icc.mp ha
    let m := Δ - a + 1
    have hm : k + 2 ≤ m := by dsimp [m]; omega
    let K : FiniteGraph := ⟨CoronaVertex m a, inferInstance, inferInstance, corona m a⟩
    have hdeg : m - 1 + a = Δ := by dsimp [m]; omega
    have hK : Admissible Δ K := by
      refine ⟨?_, corona_no_isolates m a ha1, ?_⟩
      · change 0 < Fintype.card (CoronaVertex m a)
        rw [corona_order]
        positivity
      · have hh := (corona_max_degree m a (by omega)).1
        rwa [hdeg] at hh
    have hγ : gammaP k P hL K = k + 1 + a * (m - k - 1) :=
      corona_gamma m a k (by omega) ha1 (P K) (fun D hD => hL K D hD)
        (fun D hD => hU K D hD) (property_feasible k P hL K)
    have hratio : ((k + 1 + a * (m - k - 1) : ℕ) : ℝ) / (m * (a + 1) : ℕ) =
        candidate Δ k a := by
      have hmr : (m : ℝ) = (Δ : ℝ) - a + 1 := by
        dsimp [m]
        rw [Nat.cast_add, Nat.cast_sub (by omega : a ≤ Δ)]
        norm_num
      rw [Nat.sub_sub]
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : k + 1 ≤ m)]
      push_cast
      rw [hmr]
      unfold candidate
      ring
    refine ⟨K, hK, ?_, corona_connected m a (by omega), ?_⟩
    · change (gammaP k P hL K : ℝ) / Fintype.card (CoronaVertex m a) = _
      rw [hγ, corona_order, hratio, hopt]
    · have hh := (corona_max_degree m a (by omega)).2
      rwa [hdeg] at hh

/-- Paper Theorem 6.1. Only the two sandwich inclusions are assumed:
neither hereditary closure nor isolated-extension closure is required of P. -/
theorem property_squeeze (Δ k : ℕ) (hΔ : 1 ≤ Δ) (P : PropertyFamily)
    (hL : ContainsDegenerate k P) (hU : ForbidsClique k P) :
    cProperty Δ k P hL = constant Δ k := by
  obtain ⟨K, hK, hratio, hconn, hdeg⟩ := exists_sharp_graph Δ k hΔ P hL hU
  unfold cProperty
  apply supremum_eq_of_sharp
  · rintro x ⟨L, hLadm, rfl⟩
    exact ratio_upper Δ k P hL L hLadm
  · exact ⟨K, hK, hratio.symm⟩

/-- Paper Theorem 1.1, for all Delta >= 1 and k >= 0. -/
theorem main_exact_constant (Δ k : ℕ) (hΔ : 1 ≤ Δ) :
    cDegenerate Δ k = constant Δ k :=
  property_squeeze Δ k hΔ (degenerateFamily k) (fun _ _ h => h)
    (fun _ _ h => degenerate_cliqueBound h)

end DominationTransfer
