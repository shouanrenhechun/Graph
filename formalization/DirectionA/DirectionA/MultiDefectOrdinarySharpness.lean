import DirectionA.NearHalfOrdinarySharpness
import DirectionA.OrdinaryDeletionAdditivity

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical

/-- Each successor adds seven new vertices, leaving the matching at the base. -/
def MultiDefectVertex : ℕ → ℕ → Type
  | 0, N => Fin N × Bool
  | t+1, N => Fin 7 ⊕ MultiDefectVertex t N

instance multiDefectVertexFintype : (t N : ℕ) → Fintype (MultiDefectVertex t N)
  | 0, N => inferInstanceAs (Fintype (Fin N × Bool))
  | t+1, N => by
    letI := multiDefectVertexFintype t N
    exact inferInstanceAs (Fintype (Fin 7 ⊕ MultiDefectVertex t N))

instance multiDefectVertexDecidableEq : (t N : ℕ) → DecidableEq (MultiDefectVertex t N)
  | 0, N => inferInstanceAs (DecidableEq (Fin N × Bool))
  | t+1, N => by
    letI := multiDefectVertexDecidableEq t N
    exact inferInstanceAs (DecidableEq (Fin 7 ⊕ MultiDefectVertex t N))

/-- The disjoint union of t copies of the seven-cycle and N copies of K₂. -/
def multiDefectFamily : (t N : ℕ) → SimpleGraph (MultiDefectVertex t N)
  | 0, N => matchingPadding N
  | t+1, N => sevenCycle ⊕g multiDefectFamily t N

theorem multiDefectFamily_card (t N : ℕ) :
    Fintype.card (MultiDefectVertex t N) = 7*t + 2*N := by
  induction t with
  | zero =>
    change Fintype.card (Fin N × Bool) = _
    simp [Nat.mul_comm]
  | succ t ih =>
    change Fintype.card (Fin 7 ⊕ MultiDefectVertex t N) = _
    rw [Fintype.card_sum, Fintype.card_fin, ih]
    omega

theorem multiDefectFamily_no_isolates (t N : ℕ) : NoIsolates (multiDefectFamily t N) := by
  induction t with
  | zero => exact matchingPadding_no_isolates N
  | succ t ih => exact noIsolates_disjoint_sum _ _ sevenCycle_no_isolates ih

theorem multiDefectFamily_maxDegree (t N : ℕ) : MaxDegreeLE (multiDefectFamily t N) 2 := by
  induction t with
  | zero => exact fun v => (matchingPadding_maxDegree N v).trans (by omega)
  | succ t ih =>
    exact maxDegree_disjoint_sum _ _ 2 (fun v => (sevenCycle_degree_two v).le) ih

theorem multiDefectFamily_gammaOrd (t N : ℕ) :
    gammaOrd (multiDefectFamily t N) = 3*t + N := by
  induction t with
  | zero =>
    let iBase : Fintype (Fin N × Bool) := inferInstance
    let dBase : DecidableEq (Fin N × Bool) := inferInstance
    have hBase (i : Fintype (Fin N × Bool)) (d : DecidableEq (Fin N × Bool)) :
        @gammaOrd (Fin N × Bool) i d (matchingPadding N) = N := by
      rw [show i = iBase by exact Subsingleton.elim _ _,
        show d = dBase by exact Subsingleton.elim _ _]
      exact matchingPadding_gammaOrd N
    simp only [Nat.mul_zero, Nat.zero_add]
    exact hBase _ _
  | succ t ih =>
    change gammaOrd (sevenCycle ⊕g multiDefectFamily t N) = _
    rw [gammaOrd_disjoint_sum, sevenCycle_gammaOrd, ih]
    omega

theorem multiDefectFamily_deficit (t N : ℕ) :
    ordinaryDeficit (multiDefectFamily t N) = (t:ℝ)/2 := by
  rw [ordinaryDeficit, multiDefectFamily_card, multiDefectFamily_gammaOrd]
  push_cast
  ring

theorem multiDefectFamily_half_deletion_lower (t N : ℕ) (X : Finset (MultiDefectVertex t N))
    (h : OrdinaryHalfAfterDeletion (multiDefectFamily t N) X) : 3*t ≤ X.card := by
  induction t with
  | zero => simp
  | succ t ih =>
    change Finset (Fin 7 ⊕ MultiDefectVertex t N) at X
    have hL := ordinaryHalfAfterDeletion_disjoint_sum_left sevenCycle (multiDefectFamily t N) X h
    have hR := ordinaryHalfAfterDeletion_disjoint_sum_right sevenCycle (multiDefectFamily t N) X h
    have hSeven := sevenCycle_half_deletion_card_lower X.toLeft hL
    have hRest := ih X.toRight hR
    have hCard := card_toLeft_add_card_toRight (u := X)
    calc
      3*(t+1) = 3 + 3*t := by omega
      _ ≤ X.toLeft.card + X.toRight.card := Nat.add_le_add hSeven hRest
      _ = X.card := hCard

theorem multiDefectFamily_model_deletion_lower (t N Δ : ℕ) (X : Finset (MultiDefectVertex t N))
    (h : HalfModelAfterDeletion (multiDefectFamily t N) X Δ) : 3*t ≤ X.card :=
  multiDefectFamily_half_deletion_lower t N X (halfModelAfterDeletion_ordinary_half _ X Δ h)

theorem multiDefectFamily_minimum_model_deletion (t N : ℕ) :
    ∃ X : Finset (MultiDefectVertex t N), X.card = 3*t ∧
      HalfModelAfterDeletion (multiDefectFamily t N) X 2 ∧
      ∀ Y : Finset (MultiDefectVertex t N),
        HalfModelAfterDeletion (multiDefectFamily t N) Y 2 → X.card ≤ Y.card := by
  obtain ⟨X,hX,hm⟩ := exists_ordinary_model_deletion (multiDefectFamily t N) 2 (by omega)
    (multiDefectFamily_no_isolates t N) (multiDefectFamily_maxDegree t N)
  rw [multiDefectFamily_deficit] at hX
  have huR : (X.card:ℝ) ≤ 3*(t:ℝ) := by linarith
  have hu : X.card ≤ 3*t := by exact_mod_cast huR
  have hl := multiDefectFamily_model_deletion_lower t N 2 X hm
  refine ⟨X,le_antisymm hu hl,hm,?_⟩
  exact fun Y hY => hu.trans (multiDefectFamily_model_deletion_lower t N 2 Y hY)

theorem multiDefectFamily_minimum_half_deletion (t N : ℕ) :
    ∃ X : Finset (MultiDefectVertex t N), X.card = 3*t ∧
      OrdinaryHalfAfterDeletion (multiDefectFamily t N) X ∧
      ∀ Y : Finset (MultiDefectVertex t N),
        OrdinaryHalfAfterDeletion (multiDefectFamily t N) Y → X.card ≤ Y.card := by
  obtain ⟨X,hc,hm,_⟩ := multiDefectFamily_minimum_model_deletion t N
  refine ⟨X,hc,halfModelAfterDeletion_ordinary_half _ X 2 hm,?_⟩
  intro Y hY
  rw [hc]
  exact multiDefectFamily_half_deletion_lower t N Y hY

theorem multiDefectFamily_deletionDistance (t N : ℕ) :
    ordinaryHalfDeletionDistance (multiDefectFamily t N) = 3*t := by
  obtain ⟨X,hCard,hX,_⟩ := multiDefectFamily_minimum_half_deletion t N
  obtain ⟨Y,hY,hDist⟩ := ordinaryHalfDeletionDistance_spec (multiDefectFamily t N)
  apply le_antisymm
  · calc
      _ ≤ X.card := ordinaryHalfDeletionDistance_le _ X hX
      _ = 3*t := hCard
  · calc
      3*t ≤ Y.card := multiDefectFamily_half_deletion_lower t N Y hY
      _ = _ := hDist

/-- Every positive defect multiplicity defeats each coefficient below six,
for any matching padding and any degree parameter admitting a model repair. -/
theorem multiDefectFamily_model_coefficient_sharp (c : ℝ) (hc : c < 6)
    (t N Δ : ℕ) (ht : 0 < t) (X : Finset (MultiDefectVertex t N))
    (hX : HalfModelAfterDeletion (multiDefectFamily t N) X Δ) :
    c * ordinaryDeficit (multiDefectFamily t N) < (X.card:ℝ) := by
  have htR : (0:ℝ) < t := by exact_mod_cast ht
  have hMul := mul_lt_mul_of_pos_right hc (show 0 < (t:ℝ)/2 by positivity)
  have hLower : 3*(t:ℝ) ≤ (X.card:ℝ) := by
    exact_mod_cast multiDefectFamily_model_deletion_lower t N Δ X hX
  rw [multiDefectFamily_deficit]
  linarith

/-- Padding achieves arbitrary relative closeness and order for *each* prescribed t. -/
theorem multiDefectFamily_exists_near_half_padding (t : ℕ) (ε : ℝ) (hε : 0 < ε) (B : ℕ) :
    ∃ N : ℕ, B ≤ Fintype.card (MultiDefectVertex t N) ∧
      (1/2-ε)*(Fintype.card (MultiDefectVertex t N):ℝ) ≤ gammaOrd (multiDefectFamily t N) := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((B:ℝ) + (t:ℝ)/(2*ε))
  have hb : (B:ℝ) < N := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hN
  have he : (t:ℝ)/(2*ε) < N :=
    lt_of_le_of_lt (le_add_of_nonneg_left (Nat.cast_nonneg B)) hN
  have hMul : (t:ℝ) < (N:ℝ)*(2*ε) := (div_lt_iff₀ (by positivity)).mp he
  have hNat : B ≤ N := by exact_mod_cast hb.le
  refine ⟨N,?_,?_⟩
  · rw [multiDefectFamily_card]
    omega
  · rw [multiDefectFamily_card, multiDefectFamily_gammaOrd]
    push_cast
    nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) t),
      mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) N)]

/-- Arbitrarily large near-half graphs with unbounded absolute deficit and
minimum model-deletion size exactly six times that deficit. -/
theorem exists_arbitrarily_near_half_multidefect_family (ε : ℝ) (hε : 0 < ε) (B T : ℕ) :
    ∃ t N : ℕ, max 1 T ≤ t ∧ B ≤ Fintype.card (MultiDefectVertex t N) ∧
      (1/2-ε)*(Fintype.card (MultiDefectVertex t N):ℝ) ≤ gammaOrd (multiDefectFamily t N) ∧
      ordinaryDeficit (multiDefectFamily t N) = (t:ℝ)/2 ∧
      ∃ X : Finset (MultiDefectVertex t N), X.card = 3*t ∧
        HalfModelAfterDeletion (multiDefectFamily t N) X 2 ∧
        ∀ Y : Finset (MultiDefectVertex t N),
          HalfModelAfterDeletion (multiDefectFamily t N) Y 2 → X.card ≤ Y.card := by
  let t := max 1 T
  obtain ⟨N,hB,hNear⟩ := multiDefectFamily_exists_near_half_padding t ε hε B
  exact ⟨t,N,le_rfl,hB,hNear,multiDefectFamily_deficit t N,
    multiDefectFamily_minimum_model_deletion t N⟩

end DirectionA
