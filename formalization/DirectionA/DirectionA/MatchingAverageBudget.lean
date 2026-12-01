import DirectionA.JointAvoidance

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V Ω : Type*} [Fintype V] [DecidableEq V] [Fintype Ω]

def EdgeUncovered (G : SimpleGraph V) (A : Finset V) (e : V × V) : Prop :=
  ∀ a ∈ A, ¬ G.Adj a e.1 ∧ ¬ G.Adj a e.2

noncomputable def uncoveredMatching (G : SimpleGraph V) (A : Finset V) (M : Finset (V × V)) : Finset (V × V) := by
  classical exact M.filter (EdgeUncovered G A)

noncomputable def uncoveredIndicator (G : SimpleGraph V) (A : Finset V) (e : V × V) : ℝ := by
  classical exact if EdgeUncovered G A e then 1 else 0

noncomputable def uncoveredFrequency (G : SimpleGraph V) (A : Ω → Finset V) (e : V × V) : ℝ :=
  (∑ ω : Ω, uncoveredIndicator G (A ω) e) / Fintype.card Ω

noncomputable def uncoveredSamples (G : SimpleGraph V) (A : Ω → Finset V) (e : V × V) : Finset Ω := by
  classical exact univ.filter (fun ω => EdgeUncovered G (A ω) e)

theorem uncoveredFrequency_eq_card (G : SimpleGraph V) (A : Ω → Finset V) (e : V × V) :
    uncoveredFrequency G A e =
      ((uncoveredSamples G A e).card : ℝ) / Fintype.card Ω := by
  classical simp [uncoveredFrequency, uncoveredIndicator, uncoveredSamples]

theorem uncoveredMatching_card_sum (G : SimpleGraph V) (A : Finset V) (M : Finset (V × V)) :
    ((uncoveredMatching G A M).card : ℝ) = ∑ e ∈ M, uncoveredIndicator G A e := by
  classical simp [uncoveredMatching, uncoveredIndicator]

theorem uncovered_count_frequency (G : SimpleGraph V) (A : Ω → Finset V) (M : Finset (V × V)) :
    (∑ ω : Ω, ((uncoveredMatching G (A ω) M).card : ℝ)) / Fintype.card Ω =
      ∑ e ∈ M, uncoveredFrequency G A e := by
  classical
  simp only [uncoveredMatching_card_sum, uncoveredFrequency]
  rw [sum_comm, sum_div]

theorem uncoveredMatching_deficit_budget {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    (A : Finset V) (hAC : A ⊆ K.C) (hA : DegenerateOn G k A)
    (hdom : ∀ v ∈ K.C, v ∉ A → ∃ a ∈ A, G.Adj a v)
    (hw : (∑ a ∈ A, ((K.part a).card - (1 : ℝ))) = allocationBeta K k)
    (M : Finset (V × V)) (hM : DisjointEdgeEndpoints M)
    (he : ∀ e ∈ M, G.Adj e.1 e.2) (hQ : ∀ e ∈ M, e.1 ∈ K.Q ∧ e.2 ∈ K.Q) :
    (∑ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v)) + selectionGap K k +
      (uncoveredMatching G A M).card ≤ deficit G Δ k := by
  classical
  apply deficit_pays_matching K Δ k A hAC hA hdom hw (uncoveredMatching G A M)
  · intro e he' f hf hne
    exact hM e (mem_filter.mp he').1 f (mem_filter.mp hf).1 hne
  · intro e he'; exact he e (mem_filter.mp he').1
  · intro e he'; exact hQ e (mem_filter.mp he').1
  · intro e he'; exact (mem_filter.mp he').2

/-- Exact finite averaging converts per-edge uncovered frequencies into
the shared graph-deficit budget. The selection family and its frequency
bound remain explicit hypotheses, rather than unproved probability facts. -/
theorem averaged_matching_deficit_budget {G : SimpleGraph V} (K : Allocation G) (Δ k : ℕ)
    [Nonempty Ω] (A : Ω → Finset V)
    (hAC : ∀ ω, A ω ⊆ K.C) (hA : ∀ ω, DegenerateOn G k (A ω))
    (hdom : ∀ ω, ∀ v ∈ K.C, v ∉ A ω → ∃ a ∈ A ω, G.Adj a v)
    (hw : ∀ ω, (∑ a ∈ A ω, ((K.part a).card - (1 : ℝ))) = allocationBeta K k)
    (M : Finset (V × V)) (hM : DisjointEdgeEndpoints M)
    (he : ∀ e ∈ M, G.Adj e.1 e.2) (hQ : ∀ e ∈ M, e.1 ∈ K.Q ∧ e.2 ∈ K.Q)
    (p : ℝ) (hf : ∀ e ∈ M, p ≤ uncoveredFrequency G A e) :
    (∑ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v)) + selectionGap K k +
      p * M.card ≤ deficit G Δ k := by
  classical
  have hn : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hp : p * M.card ≤ (∑ ω : Ω, ((uncoveredMatching G (A ω) M).card : ℝ)) / Fintype.card Ω := by
    rw [uncovered_count_frequency]
    have hh := sum_le_sum hf
    simpa only [sum_const, nsmul_eq_mul, mul_comm] using hh
  have hp' := (le_div_iff₀ hn).mp hp
  have hb : (∑ ω : Ω, ((∑ v ∈ K.C, localLoss Δ k (K.part v).card (degreeIn G K.C v)) +
      selectionGap K k + (uncoveredMatching G (A ω) M).card)) ≤ ∑ _ω : Ω, deficit G Δ k :=
    sum_le_sum (fun ω _ => uncoveredMatching_deficit_budget K Δ k (A ω) (hAC ω) (hA ω) (hdom ω) (hw ω) M hM he hQ)
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hb
  nlinarith

end DirectionA
