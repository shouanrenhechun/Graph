import DirectionA.PairedNeighborhood

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All witnesses are retained, not one preselected representative per target:
a different witness can survive after the first one has been destroyed. -/
noncomputable def allSavingCandidates {G : SimpleGraph V} (M : PerfectPairing G) :
    Finset (SavingTriple V) := univ.filter (SavingWitness M)

noncomputable def independentSavingCandidates {G : SimpleGraph V} (M : PerfectPairing G) :
    Finset (SavingTriple V) := univ.filter fun c => SavingWitness M c ∧ ¬ G.Adj c.2.1 c.2.2

noncomputable def savingSupportUnion {G : SimpleGraph V} (M : PerfectPairing G)
    (F : Finset (SavingTriple V)) : Finset V := F.biUnion (savingSupport M)

theorem mem_allSavingCandidates {G : SimpleGraph V} (M : PerfectPairing G) (c : SavingTriple V) :
    c ∈ allSavingCandidates M ↔ SavingWitness M c := by simp [allSavingCandidates]

theorem mem_independentSavingCandidates {G : SimpleGraph V} (M : PerfectPairing G)
    (c : SavingTriple V) : c ∈ independentSavingCandidates M ↔
      SavingWitness M c ∧ ¬ G.Adj c.2.1 c.2.2 := by simp [independentSavingCandidates]

theorem saving_support_union_closed {G : SimpleGraph V} (M : PerfectPairing G)
    (F : Finset (SavingTriple V)) : PairingClosed M (savingSupportUnion M F) := by
  intro v hv
  obtain ⟨c,hc,hvc⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨c,hc,saving_support_closed M c v hvc⟩

theorem saving_support_union_card {G : SimpleGraph V} (M : PerfectPairing G)
    (F : Finset (SavingTriple V)) : (savingSupportUnion M F).card ≤ 6*F.card := by
  calc
    _ ≤ ∑ c ∈ F, (savingSupport M c).card := card_biUnion_le
    _ ≤ ∑ _c ∈ F, (6:ℕ) := sum_le_sum (fun c _ => saving_support_card M c)
    _ = _ := by simp [Nat.mul_comm]

theorem selected_saving_support_subset {G : SimpleGraph V} (M : PerfectPairing G)
    {F : Finset (SavingTriple V)} {c : SavingTriple V} (hc : c ∈ F) :
    savingSupport M c ⊆ savingSupportUnion M F := fun _ hv => mem_biUnion.mpr ⟨c,hc,hv⟩

/-- Coverage implies that every candidate support meets the expanded selected
union. This proves destruction of every remaining witness, without counting
target pairs or assuming the original non-saving pairs stay unchanged. -/
theorem separated_cover_hits_expansion {G : SimpleGraph V} (M : PerfectPairing G)
    (T F : Finset (SavingTriple V))
    (hcover : ∀ c ∈ T, ∃ d ∈ F, c = d ∨ SavingConflict M c d)
    (c : SavingTriple V) (hc : c ∈ T) :
    ¬ Disjoint (savingSupport M c) (pairingExpansion M (savingSupportUnion M F)) := by
  intro hdis
  obtain ⟨d,hd,he | hconf⟩ := hcover c hc
  · subst d
    have hu : c.1 ∈ savingSupport M c := saving_target_subset_support M c (by simp [savingTarget])
    exact disjoint_left.mp hdis hu (pairing_expansion_contains M _ (selected_saving_support_subset M hd hu))
  · apply hconf
    have hsub : savingSupport M d ⊆ pairingExpansion M (savingSupportUnion M F) :=
      (selected_saving_support_subset M hd).trans (pairing_expansion_contains M _)
    refine ⟨hdis.mono (subset_refl _) hsub,?_⟩
    intro x hx y hy hxy
    have hxX := pairing_expansion_neighbor M _ (selected_saving_support_subset M hd hy) hxy.symm
    exact disjoint_left.mp hdis hx hxX

theorem saving_packing_expansion_cost {G : SimpleGraph V} (M : PerfectPairing G)
    (F : Finset (SavingTriple V)) (Δ : ℕ) (hΔ : 1 ≤ Δ) (hMax : MaxDegreeLE G Δ)
    (δ : ℝ) (ht : (F.card:ℝ) ≤ δ) :
    ((pairingExpansion M (savingSupportUnion M F)).card:ℝ) ≤ 6*(2*(Δ:ℝ)-1)*δ := by
  have h1 := pairing_expansion_card M _ (saving_support_union_closed M F) Δ hΔ hMax
  have h2 := Nat.mul_le_mul_left (2*Δ-1) (saving_support_union_card M F)
  have hn : (pairingExpansion M (savingSupportUnion M F)).card ≤ 6*(2*Δ-1)*F.card := by
    nlinarith
  have hR : ((pairingExpansion M (savingSupportUnion M F)).card:ℝ) ≤
      6*((2*Δ-1:ℕ):ℝ)*(F.card:ℝ) := by exact_mod_cast hn
  have he : ((2*Δ-1:ℕ):ℝ) = 2*(Δ:ℝ)-1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [he] at hR
  have hΔR : (1:ℝ) ≤ Δ := by exact_mod_cast hΔ
  exact hR.trans (mul_le_mul_of_nonneg_left ht (by linarith))

theorem separated_deletion_lift_not_mem {G : SimpleGraph V} (M : PerfectPairing G)
    (T F : Finset (SavingTriple V))
    (hcover : ∀ c ∈ T, ∃ d ∈ F, c = d ∨ SavingConflict M c d)
    (c : SavingTriple {v // v ∉ pairingExpansion M (savingSupportUnion M F)}) :
    liftSavingTriple c ∉ T := by
  intro hc
  exact separated_cover_hits_expansion M T F hcover _ hc
    (lifted_saving_support_avoids M _
      (pairing_expansion_closed M _ (saving_support_union_closed M F)) c)

end DirectionA
