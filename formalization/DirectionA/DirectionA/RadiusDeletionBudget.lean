import DirectionA.PackingRadiusCover

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators
variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι]

noncomputable def ownedCoreDeletion {G : SimpleGraph V} (K : Allocation G) (X : Finset V) : Finset V :=
  X ∪ X.biUnion K.part

theorem ownedCoreDeletion_card {G : SimpleGraph V} (K : Allocation G) (X : Finset V) (A : ℕ)
    (hA : ∀ x ∈ X, (K.part x).card + 1 ≤ A) : (ownedCoreDeletion K X).card ≤ A * X.card := by
  classical
  have hu := card_union_le X (X.biUnion K.part)
  have hb := card_biUnion_le (s := X) (t := K.part)
  have hs : (∑ x ∈ X, ((K.part x).card + 1)) ≤ ∑ _x ∈ X, A := sum_le_sum hA
  simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, mul_one] at hs
  unfold ownedCoreDeletion
  nlinarith

theorem radiusThreeCost_nonneg (D : ℕ) (hD : 1 ≤ D) : 0 ≤ radiusThreeCost D := by
  rw [← radiusThreeCost_nat_cast D hD]
  positivity

/-- Charge the actual candidate endpoints and all their assigned vertices
to the already proved multi-block selection-gap budget. -/
theorem packing_owned_deletion_budget {G : SimpleGraph V} (K : Allocation G) (k D A : ℕ)
    (wmin : ℝ) (S : Finset V) (hS : S ⊆ K.C) (hD2 : 2 ≤ D)
    (hD : ∀ x ∈ S, degreeIn G S x ≤ D) (hwmin : 0 < wmin)
    (E s : Finset ι) (hs : s ⊆ E) (u v : ι → V)
    (hAdj : ∀ i ∈ E, G.Adj (u i) (v i))
    (hblock : ∀ i ∈ E, swapBlock G K.C (u i) (v i) ⊆ S)
    (hcover : ∀ i ∈ E, ∃ j ∈ s, (swapBlock G K.C (u i) (v i) ∩ swapBlock G K.C (u j) (v j)).Nonempty)
    (hA : ∀ x ∈ candidateEndpoints E u v, (K.part x).card + 1 ≤ A)
    (hbudget : (s.card : ℝ) * uniformSwitchCoefficient D k wmin ≤ selectionGap K k) :
    ((ownedCoreDeletion K (candidateEndpoints E u v)).card : ℝ) ≤
      ((A : ℝ) * radiusThreeCost D / uniformSwitchCoefficient D k wmin) * selectionGap K k := by
  have hD1 : 1 ≤ D := by omega
  have hc := packing_endpoints_card_bound_restrict G K.C S hS D hD1 hD E s hs u v hAdj hblock hcover
  have ho : ((ownedCoreDeletion K (candidateEndpoints E u v)).card : ℝ) ≤
      (A : ℝ) * (candidateEndpoints E u v).card := by exact_mod_cast ownedCoreDeletion_card K _ A hA
  have ha : 0 ≤ (A : ℝ) := Nat.cast_nonneg _
  have hr := radiusThreeCost_nonneg D hD1
  have hp := uniformSwitchCoefficient_pos D k hD2 hwmin
  have hcost : ((ownedCoreDeletion K (candidateEndpoints E u v)).card : ℝ) ≤
      ((A : ℝ) * radiusThreeCost D) * s.card := by
    have hh := mul_le_mul_of_nonneg_left hc ha
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hbudget (mul_nonneg ha hr)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hp).mpr
  have hh := mul_le_mul_of_nonneg_right hcost hp.le
  nlinarith

/-- A real vertex-deletion cost bound for the exchange stage, conditional
on its explicit candidate-block and previously proved gain certificates.
It does not assert that the remaining graph is an equality graph. -/
theorem packing_owned_deletion_sixth_power {G : SimpleGraph V} (K : Allocation G) (Δ k D A : ℕ)
    (wmin : ℝ) (S : Finset V) (hS : S ⊆ K.C) (hD2 : 2 ≤ D) (hDΔ : D ≤ Δ)
    (hD : ∀ x ∈ S, degreeIn G S x ≤ D) (hwmin : 0 < wmin) (hAw : (A : ℝ) ≤ 4 * wmin)
    (E s : Finset ι) (hs : s ⊆ E) (u v : ι → V)
    (hAdj : ∀ i ∈ E, G.Adj (u i) (v i))
    (hblock : ∀ i ∈ E, swapBlock G K.C (u i) (v i) ⊆ S)
    (hcover : ∀ i ∈ E, ∃ j ∈ s, (swapBlock G K.C (u i) (v i) ∩ swapBlock G K.C (u j) (v j)).Nonempty)
    (hA : ∀ x ∈ candidateEndpoints E u v, (K.part x).card + 1 ≤ A)
    (hbudget : (s.card : ℝ) * uniformSwitchCoefficient D k wmin ≤ selectionGap K k) :
    ((ownedCoreDeletion K (candidateEndpoints E u v)).card : ℝ) ≤
      32 * (Δ : ℝ)^6 * selectionGap K k := by
  have hc := packing_owned_deletion_budget K k D A wmin S hS hD2 hD hwmin E s hs u v hAdj hblock hcover hA hbudget
  have hp := exchange_cost_polynomial_bound Δ D k A wmin hD2 hDΔ hwmin (Nat.cast_nonneg _) hAw
  exact hc.trans (mul_le_mul_of_nonneg_right hp (selectionGap_nonneg K k))

/-- The exchange-stage deletion bound from local graph hypotheses alone:
the maximal packing, overlap certificate and gain budget are constructed
inside the proof rather than supplied as assumptions. -/
theorem candidate_owned_deletion_sixth_power {G : SimpleGraph V} (K : Allocation G) (Δ k D A : ℕ)
    (wmin : ℝ) (S : Finset V) (hS : S ⊆ K.C) (hD2 : 2 ≤ D) (hDΔ : D ≤ Δ)
    (hD : ∀ x ∈ S, degreeIn G S x ≤ D) (hwmin : 0 < wmin) (hAw : (A : ℝ) ≤ 4 * wmin)
    (E : Finset ι) (u v : ι → V)
    (hu : ∀ i ∈ E, u i ∈ K.C) (hv : ∀ i ∈ E, v i ∈ K.C) (hAdj : ∀ i ∈ E, G.Adj (u i) (v i))
    (hdu0 : ∀ i ∈ E, 2 * k + 2 ≤ degreeIn G K.C (u i))
    (hdv0 : ∀ i ∈ E, 2 * k + 2 ≤ degreeIn G K.C (v i))
    (hdu : ∀ i ∈ E, degreeIn G K.C (u i) ≤ D) (hdv : ∀ i ∈ E, degreeIn G K.C (v i) ≤ D)
    (hwu : ∀ i ∈ E, wmin ≤ (K.part (u i)).card - (1 : ℝ))
    (hwv : ∀ i ∈ E, wmin ≤ (K.part (v i)).card - (1 : ℝ))
    (hne : ∀ i ∈ E, closedWithin G K.C (u i) ≠ closedWithin G K.C (v i))
    (hblock : ∀ i ∈ E, swapBlock G K.C (u i) (v i) ⊆ S)
    (hA : ∀ x ∈ candidateEndpoints E u v, (K.part x).card + 1 ≤ A) :
    ((ownedCoreDeletion K (candidateEndpoints E u v)).card : ℝ) ≤
      32 * (Δ : ℝ)^6 * selectionGap K k := by
  obtain ⟨s, hs, hdis, hcover, hb⟩ := exists_defect_packing_budget G K.C k D
    (fun c => (K.part c).card - (1 : ℝ)) wmin E u v hu hv hAdj hdu0 hdv0 hdu hdv hwmin.le hwu hwv hne
  change (s.card : ℝ) * uniformSwitchCoefficient D k wmin ≤ selectionGap K k at hb
  exact packing_owned_deletion_sixth_power K Δ k D A wmin S hS hD2 hDΔ hD hwmin hAw
    E s hs u v hAdj hblock hcover hA hb

end DirectionA
