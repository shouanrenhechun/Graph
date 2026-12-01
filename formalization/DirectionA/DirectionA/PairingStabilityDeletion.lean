import DirectionA.SavingSupportCover
import DirectionA.IndependentNonsaving

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem nonsaving_pairing_model_classification {G : SimpleGraph V} (M : PerfectPairing G)
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (hMax : MaxDegreeLE G Δ) (hn : ∀ v, ¬ OrdinarySaving M v) :
    ∀ u, HalfComponentModel (G.induce {z | G.Reachable u z}) Δ := by
  intro u
  letI : Fintype {z // G.Reachable u z} := Fintype.ofFinite _
  have hF := maxDegree_induce {z | G.Reachable u z} Δ hMax
  rcases nonsaving_component_classification M hn u with hs | hl
  · obtain ⟨e⟩ := hs
    exact Or.inl ⟨square_iso_degree_bound e Δ hF,⟨e⟩⟩
  · obtain ⟨C,⟨e⟩⟩ := hl
    exact halfComponentModel_of_leaf_iso e Δ hΔ hF

theorem ordinary_nonsaving_after_cover {G : SimpleGraph V} (M : PerfectPairing G)
    (F : Finset (SavingTriple V))
    (hcover : ∀ c ∈ allSavingCandidates M, ∃ d ∈ F, c = d ∨ SavingConflict M c d) :
    ∀ v, ¬ OrdinarySaving
      (pairing_after_deletion M (pairingExpansion M (savingSupportUnion M F))
        (pairing_expansion_closed M _ (saving_support_union_closed M F))) v := by
  intro v hs
  obtain ⟨c,_,hc⟩ := (ordinarySaving_iff_witness _ v).mp hs
  have hl := savingWitness_after_deletion_lift M _
    (pairing_expansion_closed M _ (saving_support_union_closed M F)) c hc
  exact separated_deletion_lift_not_mem M _ F hcover c ((mem_allSavingCandidates M _).mpr hl)

theorem independent_nonsaving_after_cover {G : SimpleGraph V} (M : PerfectPairing G)
    (F : Finset (SavingTriple V))
    (hcover : ∀ c ∈ independentSavingCandidates M, ∃ d ∈ F, c = d ∨ SavingConflict M c d) :
    ∀ c : SavingTriple {v // v ∉ pairingExpansion M (savingSupportUnion M F)},
      ¬ (SavingWitness
        (pairing_after_deletion M (pairingExpansion M (savingSupportUnion M F))
          (pairing_expansion_closed M _ (saving_support_union_closed M F))) c ∧
        ¬ (G.induce {v | v ∉ pairingExpansion M (savingSupportUnion M F)}).Adj c.2.1 c.2.2) := by
  intro c ⟨hc,hind⟩
  have hl := savingWitness_after_deletion_lift M _
    (pairing_expansion_closed M _ (saving_support_union_closed M F)) c hc
  exact separated_deletion_lift_not_mem M _ F hcover c
    ((mem_independentSavingCandidates M _).mpr ⟨hl,hind⟩)

/-- Improved H.7 with an actual matching-preserving deletion and actual
corona/C4 component isomorphisms. The coefficient is linear in Delta. -/
theorem exists_pairing_degenerate_model_deletion {G : SimpleGraph V} (M : PerfectPairing G)
    (Δ k : ℕ) (hΔ : 1 ≤ Δ) (hMax : MaxDegreeLE G Δ) (hk : 1 ≤ k) :
    ∃ X : Finset V, (X.card:ℝ) ≤ 6*(2*(Δ:ℝ)-1)*halfDeficit G k ∧
      Nonempty (PerfectPairing (G.induce {v | v ∉ X})) ∧ HalfModelAfterDeletion G X Δ := by
  obtain ⟨F,_,_,hcover,D,_,_,_,ht⟩ := exists_ordinary_saving_packing M k hk
    (allSavingCandidates M) (fun c hc => (mem_allSavingCandidates M c).mp hc)
  let X := pairingExpansion M (savingSupportUnion M F)
  have hX : PairingClosed M X := pairing_expansion_closed M _ (saving_support_union_closed M F)
  let N := pairing_after_deletion M X hX
  refine ⟨X,saving_packing_expansion_cost M F Δ hΔ hMax _ ht,⟨N⟩,?_⟩
  exact nonsaving_pairing_model_classification N Δ hΔ (maxDegree_induce _ Δ hMax)
    (ordinary_nonsaving_after_cover M F hcover)

theorem near_half_pairing_degenerate_model_deletion {G : SimpleGraph V} (M : PerfectPairing G)
    (Δ k : ℕ) (hΔ : 1 ≤ Δ) (hMax : MaxDegreeLE G Δ) (hk : 1 ≤ k)
    (ε : ℝ) (hnear : (1/2-ε)*(Fintype.card V:ℝ) ≤ gammaK G k) :
    ∃ X : Finset V, (X.card:ℝ) ≤ 6*(2*(Δ:ℝ)-1)*ε*Fintype.card V ∧
      Nonempty (PerfectPairing (G.induce {v | v ∉ X})) ∧ HalfModelAfterDeletion G X Δ := by
  obtain ⟨X,hX,hN,hm⟩ := exists_pairing_degenerate_model_deletion M Δ k hΔ hMax hk
  refine ⟨X,hX.trans ?_,hN,hm⟩
  have hb : halfDeficit G k ≤ ε*Fintype.card V := by unfold halfDeficit; nlinarith
  have hΔR : (1:ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hh := mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 6*(2*(Δ:ℝ)-1))
  simpa only [mul_assoc] using hh

/-- Improved H.8. Only independent saving witnesses are excluded; the
remaining graph is not asserted to belong to the ordinary corona/C4 family. -/
theorem exists_pairing_independent_half_deletion {G : SimpleGraph V} (M : PerfectPairing G)
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (hMax : MaxDegreeLE G Δ) :
    ∃ X : Finset V, (X.card:ℝ) ≤ 6*(2*(Δ:ℝ)-1)*halfDeficit G 0 ∧
      Nonempty (PerfectPairing (G.induce {v | v ∉ X})) ∧
      2*gammaK (G.induce {v | v ∉ X}) 0 = Fintype.card {v // v ∉ X} := by
  obtain ⟨F,_,_,hcover,D,_,_,_,ht⟩ := exists_independent_saving_packing M
    (independentSavingCandidates M)
    (fun c hc => ((mem_independentSavingCandidates M c).mp hc).1)
    (fun c hc => ((mem_independentSavingCandidates M c).mp hc).2)
  let X := pairingExpansion M (savingSupportUnion M F)
  have hX : PairingClosed M X := pairing_expansion_closed M _ (saving_support_union_closed M F)
  let N := pairing_after_deletion M X hX
  exact ⟨X,saving_packing_expansion_cost M F Δ hΔ hMax _ ht,⟨N⟩,
    independent_nonsaving_gamma_half N (independent_nonsaving_after_cover M F hcover)⟩

theorem near_half_pairing_independent_deletion {G : SimpleGraph V} (M : PerfectPairing G)
    (Δ : ℕ) (hΔ : 1 ≤ Δ) (hMax : MaxDegreeLE G Δ)
    (ε : ℝ) (hnear : (1/2-ε)*(Fintype.card V:ℝ) ≤ gammaK G 0) :
    ∃ X : Finset V, (X.card:ℝ) ≤ 6*(2*(Δ:ℝ)-1)*ε*Fintype.card V ∧
      Nonempty (PerfectPairing (G.induce {v | v ∉ X})) ∧
      2*gammaK (G.induce {v | v ∉ X}) 0 = Fintype.card {v // v ∉ X} := by
  obtain ⟨X,hX,hN,hh⟩ := exists_pairing_independent_half_deletion M Δ hΔ hMax
  refine ⟨X,hX.trans ?_,hN,hh⟩
  have hb : halfDeficit G 0 ≤ ε*Fintype.card V := by unfold halfDeficit; nlinarith
  have hΔR : (1:ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hm := mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 6*(2*(Δ:ℝ)-1))
  simpa only [mul_assoc] using hm

end DirectionA
