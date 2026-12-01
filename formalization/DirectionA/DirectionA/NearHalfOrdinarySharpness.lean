import DirectionA.OrdinaryDisjointSum
import DirectionA.ComponentAdditivity

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical

/-- N disjoint copies of K2, as a single-leaf corona of an edgeless base. -/
def matchingPadding (N : ℕ) : SimpleGraph (Fin N × Bool) :=
  leafCorona (⊥ : SimpleGraph (Fin N))

theorem matchingPadding_no_isolates (N : ℕ) : NoIsolates (matchingPadding N) := by
  rintro ⟨v,b⟩
  refine ⟨(v,!b),?_⟩
  cases b <;> rfl

theorem matchingPadding_maxDegree (N : ℕ) : MaxDegreeLE (matchingPadding N) 1 := by
  rintro ⟨v,b⟩
  cases b
  · rw [matchingPadding,leafCorona_core_degree]
    have hz : degreeIn (⊥ : SimpleGraph (Fin N)) univ v=0 := by
      simp [degreeIn,neighbors]
    omega
  · rw [matchingPadding,leafCorona_leaf_degree]

theorem matchingPadding_gammaOrd (N : ℕ) : gammaOrd (matchingPadding N)=N := by
  have hu := gamma_le (matchingPadding N) (fun _ => True) (exists_ordinary_dominating _)
    (leafSet_dominates (⊥ : SimpleGraph (Fin N)) ∅) trivial
  obtain ⟨D,hD,_,hc⟩ := gamma_spec (matchingPadding N) (fun _ => True) (exists_ordinary_dominating _)
  have hl := card_le_card (leafSet_forced (⊥ : SimpleGraph (Fin N)) hD)
  rw [card_leafSet,Fintype.card_fin] at hu hl
  change gammaOrd (matchingPadding N) ≤ N at hu
  change D.card=gammaOrd (matchingPadding N) at hc
  omega

abbrev SevenPaddingVertex (N : ℕ) := Fin 7 ⊕ (Fin N × Bool)

/-- One C7 and an arbitrary number of equality components. -/
def sevenPaddingFamily (N : ℕ) : SimpleGraph (SevenPaddingVertex N) :=
  sevenCycle ⊕g matchingPadding N

theorem sevenPaddingFamily_card (N : ℕ) : Fintype.card (SevenPaddingVertex N)=7+2*N := by
  simp [SevenPaddingVertex,Nat.mul_comm]

theorem sevenPaddingFamily_no_isolates (N : ℕ) : NoIsolates (sevenPaddingFamily N) :=
  noIsolates_disjoint_sum _ _ sevenCycle_no_isolates (matchingPadding_no_isolates N)

theorem sevenPaddingFamily_maxDegree (N : ℕ) : MaxDegreeLE (sevenPaddingFamily N) 2 :=
  maxDegree_disjoint_sum _ _ 2 (fun v => (sevenCycle_degree_two v).le)
    (fun v => (matchingPadding_maxDegree N v).trans (by omega))

theorem sevenPaddingFamily_gammaOrd (N : ℕ) : gammaOrd (sevenPaddingFamily N)=3+N := by
  rw [sevenPaddingFamily,gammaOrd_disjoint_sum,sevenCycle_gammaOrd,matchingPadding_gammaOrd]

theorem sevenPaddingFamily_deficit (N : ℕ) : ordinaryDeficit (sevenPaddingFamily N)=1/2 := by
  rw [ordinaryDeficit,sevenPaddingFamily_card,sevenPaddingFamily_gammaOrd]
  push_cast
  ring

theorem sevenPaddingFamily_half_deletion_lower (N : ℕ) (X : Finset (SevenPaddingVertex N))
    (h : OrdinaryHalfAfterDeletion (sevenPaddingFamily N) X) : 3 ≤ X.card := by
  have hl := ordinaryHalfAfterDeletion_disjoint_sum_left sevenCycle (matchingPadding N) X h
  exact (sevenCycle_half_deletion_card_lower X.toLeft hl).trans card_toLeft_le

theorem sevenPaddingFamily_model_deletion_lower (N Δ : ℕ) (X : Finset (SevenPaddingVertex N))
    (h : HalfModelAfterDeletion (sevenPaddingFamily N) X Δ) : 3 ≤ X.card :=
  sevenPaddingFamily_half_deletion_lower N X
    (halfModelAfterDeletion_ordinary_half _ X Δ h)

theorem sevenPaddingFamily_minimum_model_deletion (N : ℕ) :
    ∃ X : Finset (SevenPaddingVertex N), X.card=3 ∧
      HalfModelAfterDeletion (sevenPaddingFamily N) X 2 ∧
      ∀ Y : Finset (SevenPaddingVertex N),
        HalfModelAfterDeletion (sevenPaddingFamily N) Y 2 → X.card ≤ Y.card := by
  obtain ⟨X,hX,hm⟩ := exists_ordinary_model_deletion (sevenPaddingFamily N) 2 (by omega)
    (sevenPaddingFamily_no_isolates N) (sevenPaddingFamily_maxDegree N)
  rw [sevenPaddingFamily_deficit] at hX
  have hl := sevenPaddingFamily_model_deletion_lower N 2 X hm
  have hr : (X.card:ℝ) ≤ 3 := by linarith
  have hn : X.card≤3 := by exact_mod_cast hr
  refine ⟨X,by omega,hm,?_⟩
  intro Y hY
  exact hn.trans (sevenPaddingFamily_model_deletion_lower N 2 Y hY)

/-- Arbitrarily large and arbitrarily close to half order, while the
minimum model deletion remains exactly six times the actual deficit. -/
theorem exists_arbitrarily_near_half_sharp_family (ε : ℝ) (hε : 0<ε) (B : ℕ) :
    ∃ N : ℕ, B ≤ Fintype.card (SevenPaddingVertex N) ∧
      (1/2-ε)*(Fintype.card (SevenPaddingVertex N):ℝ) ≤ gammaOrd (sevenPaddingFamily N) ∧
      ordinaryDeficit (sevenPaddingFamily N)=1/2 ∧
      ∃ X : Finset (SevenPaddingVertex N), X.card=3 ∧
        HalfModelAfterDeletion (sevenPaddingFamily N) X 2 ∧
        ∀ Y : Finset (SevenPaddingVertex N),
          HalfModelAfterDeletion (sevenPaddingFamily N) Y 2 → X.card ≤ Y.card := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((B:ℝ)+1/(2*ε))
  have hNb : (B:ℝ)<N := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hN
  have hNe : 1/(2*ε)<(N:ℝ) := lt_of_le_of_lt (le_add_of_nonneg_left (Nat.cast_nonneg B)) hN
  have hmul : (1:ℝ)<(N:ℝ)*(2*ε) := (div_lt_iff₀ (by positivity)).mp hNe
  have hn : B≤N := by exact_mod_cast hNb.le
  refine ⟨N,?_,?_,sevenPaddingFamily_deficit N,sevenPaddingFamily_minimum_model_deletion N⟩
  · rw [sevenPaddingFamily_card]
    omega
  · rw [sevenPaddingFamily_card,sevenPaddingFamily_gammaOrd]
    push_cast
    nlinarith

/-- Even on arbitrarily near-half graphs of arbitrarily large order,
every actual model deletion costs strictly more than c times the deficit
whenever c<6. The witness graphs already have maximum degree two. -/
theorem near_half_ordinary_coefficient_sharp (c ε : ℝ) (hc : c<6) (hε : 0<ε) (B : ℕ) :
    ∃ N : ℕ, B ≤ Fintype.card (SevenPaddingVertex N) ∧
      (1/2-ε)*(Fintype.card (SevenPaddingVertex N):ℝ) ≤ gammaOrd (sevenPaddingFamily N) ∧
      ∀ X : Finset (SevenPaddingVertex N), HalfModelAfterDeletion (sevenPaddingFamily N) X 2 →
        c*ordinaryDeficit (sevenPaddingFamily N) < (X.card:ℝ) := by
  obtain ⟨N,hB,hn,hd,_⟩ := exists_arbitrarily_near_half_sharp_family ε hε B
  refine ⟨N,hB,hn,?_⟩
  intro X hX
  have hl : (3:ℝ) ≤ X.card := by exact_mod_cast sevenPaddingFamily_model_deletion_lower N 2 X hX
  rw [hd]
  linarith

end DirectionA
