import DirectionA.PathThreeRepair

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical

def HalfPathVertex : ℕ → ℕ → Type
  | 0, N => Fin N × Bool
  | t+1, N => Fin 3 ⊕ HalfPathVertex t N

instance halfPathVertexFintype : (t N : ℕ) → Fintype (HalfPathVertex t N)
  | 0, N => inferInstanceAs (Fintype (Fin N × Bool))
  | t+1, N => by
    letI := halfPathVertexFintype t N
    exact inferInstanceAs (Fintype (Fin 3 ⊕ HalfPathVertex t N))

instance halfPathVertexDecidableEq : (t N : ℕ) → DecidableEq (HalfPathVertex t N)
  | 0, N => inferInstanceAs (DecidableEq (Fin N × Bool))
  | t+1, N => by
    letI := halfPathVertexDecidableEq t N
    exact inferInstanceAs (DecidableEq (Fin 3 ⊕ HalfPathVertex t N))

/-- The actual A6 half-range family t P3 disjoint-union N K2. -/
def halfPathFamily : (t N : ℕ) → SimpleGraph (HalfPathVertex t N)
  | 0, N => matchingPadding N
  | t+1, N => pathThree ⊕g halfPathFamily t N

theorem halfPathFamily_card (t N : ℕ) : Fintype.card (HalfPathVertex t N) = 3*t+2*N := by
  induction t with
  | zero => change Fintype.card (Fin N × Bool) = _; simp [Nat.mul_comm]
  | succ t ih =>
    change Fintype.card (Fin 3 ⊕ HalfPathVertex t N) = _
    rw [Fintype.card_sum,Fintype.card_fin,ih]
    omega

theorem halfPathFamily_no_isolates (t N : ℕ) : NoIsolates (halfPathFamily t N) := by
  induction t with
  | zero => exact matchingPadding_no_isolates N
  | succ t ih => exact noIsolates_disjoint_sum _ _ pathThree_no_isolates ih

theorem halfPathFamily_maxDegree (t N : ℕ) : MaxDegreeLE (halfPathFamily t N) 2 := by
  induction t with
  | zero => exact fun v => (matchingPadding_maxDegree N v).trans (by omega)
  | succ t ih => exact maxDegree_disjoint_sum _ _ 2 pathThree_maxDegree ih

theorem halfPathFamily_gammaK (t N k : ℕ) : gammaK (halfPathFamily t N) k = t+N := by
  induction t with
  | zero =>
    let iBase : Fintype (Fin N × Bool) := inferInstance
    let dBase : DecidableEq (Fin N × Bool) := inferInstance
    have hb (i : Fintype (Fin N × Bool)) (d : DecidableEq (Fin N × Bool)) :
        @gammaK (Fin N × Bool) i d (matchingPadding N) k = N := by
      rw [show i=iBase from Subsingleton.elim _ _,show d=dBase from Subsingleton.elim _ _]
      exact matchingPadding_gammaK N k
    simp only [Nat.zero_add]
    exact hb _ _
  | succ t ih =>
    change gammaK (pathThree ⊕g halfPathFamily t N) k = _
    rw [gammaK_disjoint_sum,pathThree_gammaK,ih]
    omega

theorem halfPathFamily_deficit (t N k : ℕ) : halfDeficit (halfPathFamily t N) k = (t:ℝ)/2 := by
  rw [halfDeficit,halfPathFamily_card,halfPathFamily_gammaK]
  push_cast
  ring

theorem halfPathFamily_paper_deficit (t N Δ k : ℕ) (hhalf : Δ ≤ 2*k+3) :
    deficit (halfPathFamily t N) Δ k = (t:ℝ)/2 := by
  rw [deficit_eq_half Δ k hhalf,halfPathFamily_deficit]

theorem halfPathFamily_deletionDistance (t N : ℕ) :
    ordinaryHalfDeletionDistance (halfPathFamily t N) = t := by
  induction t with
  | zero =>
    let iBase : Fintype (Fin N × Bool) := inferInstance
    let dBase : DecidableEq (Fin N × Bool) := inferInstance
    have hb (i : Fintype (Fin N × Bool)) (d : DecidableEq (Fin N × Bool)) :
        @ordinaryHalfDeletionDistance (Fin N × Bool) i d (matchingPadding N) = 0 := by
      rw [show i=iBase from Subsingleton.elim _ _,show d=dBase from Subsingleton.elim _ _]
      exact matchingPadding_deletionDistance N
    exact hb _ _
  | succ t ih =>
    change ordinaryHalfDeletionDistance (pathThree ⊕g halfPathFamily t N) = _
    rw [ordinaryHalfDeletionDistance_disjoint_sum,pathThree_deletionDistance,ih]
    omega

/-- The true minimum distance to the complete k-half equality class, not
just to a prescribed matching witness. The empty graph is allowed. -/
theorem halfPathFamily_minimum_equality_deletion (t N k : ℕ) :
    ∃ X : Finset (HalfPathVertex t N), X.card=t ∧
      NoIsolates ((halfPathFamily t N).induce {v | v ∉ X}) ∧
      (gammaK ((halfPathFamily t N).induce {v | v ∉ X}) k : ℝ) =
        (Fintype.card {v // v ∉ X} : ℝ)/2 ∧
      ∀ Y : Finset (HalfPathVertex t N),
        NoIsolates ((halfPathFamily t N).induce {v | v ∉ Y}) →
        (gammaK ((halfPathFamily t N).induce {v | v ∉ Y}) k : ℝ) =
          (Fintype.card {v // v ∉ Y} : ℝ)/2 → t ≤ Y.card := by
  obtain ⟨X,hX,hc⟩ := ordinaryHalfDeletionDistance_spec (halfPathFamily t N)
  rw [halfPathFamily_deletionDistance] at hc
  obtain ⟨hn,he⟩ := (degree_two_half_equality_after_deletion_iff _
    (halfPathFamily_maxDegree t N) X k).mpr hX
  refine ⟨X,hc,hn,he,?_⟩
  intro Y hno hhalf
  have hy := (degree_two_half_equality_after_deletion_iff _
    (halfPathFamily_maxDegree t N) Y k).mp ⟨hno,hhalf⟩
  have hl := ordinaryHalfDeletionDistance_le _ Y hy
  rwa [halfPathFamily_deletionDistance] at hl

theorem halfPathFamily_minimum_model_deletion (t N : ℕ) :
    ∃ X : Finset (HalfPathVertex t N), X.card=t ∧ HalfModelAfterDeletion (halfPathFamily t N) X 2 ∧
      ∀ Y : Finset (HalfPathVertex t N), HalfModelAfterDeletion (halfPathFamily t N) Y 2 → t ≤ Y.card := by
  obtain ⟨X,hX,hc,hl⟩ := ordinaryHalfDeletionDistance_model_spec (halfPathFamily t N) 2
    (by omega) (halfPathFamily_maxDegree t N)
  rw [halfPathFamily_deletionDistance] at hc hl
  exact ⟨X,hc,hX,hl⟩

/-- The same exact minimum for the full A4 component family, with every
fixed degree parameter in the half range that admits the path witness. -/
theorem halfPathFamily_minimum_full_model_deletion (t N Δ k : ℕ)
    (hΔ : 2≤Δ) (hhalf : Δ≤2*k+3) :
    ∃ X : Finset (HalfPathVertex t N), X.card=t ∧
      NoIsolates ((halfPathFamily t N).induce {v | v ∉ X}) ∧
      (∀ c : ((halfPathFamily t N).induce {v | v ∉ X}).ConnectedComponent,
        HalfRangeComponentModel c.toSimpleGraph Δ k) ∧
      ∀ Y : Finset (HalfPathVertex t N),
        NoIsolates ((halfPathFamily t N).induce {v | v ∉ Y}) →
        (∀ c : ((halfPathFamily t N).induce {v | v ∉ Y}).ConnectedComponent,
          HalfRangeComponentModel c.toSimpleGraph Δ k) → t≤Y.card := by
  have hm : MaxDegreeLE (halfPathFamily t N) Δ :=
    fun v => (halfPathFamily_maxDegree t N v).trans hΔ
  obtain ⟨X,hc,hn,he,hl⟩ := halfPathFamily_minimum_equality_deletion t N k
  have hx := maxDegree_induce {v | v ∉ X} Δ hm
  have hmodel := (half_range_equality_iff_connectedComponents _ Δ k (by omega)
    hhalf hn hx).mp he
  refine ⟨X,hc,hn,hmodel,?_⟩
  intro Y hy hmodels
  have hmy := maxDegree_induce {v | v ∉ Y} Δ hm
  exact hl Y hy ((half_range_equality_iff_connectedComponents _ Δ k (by omega)
    hhalf hy hmy).mpr hmodels)

/-- Padding by equality components makes relative deficit arbitrarily small
while preserving every prescribed absolute defect multiplicity. -/
theorem halfPathFamily_exists_near_half_padding (t k : ℕ) (ε : ℝ) (hε : 0<ε) (B : ℕ) :
    ∃ N : ℕ, B ≤ Fintype.card (HalfPathVertex t N) ∧
      (1/2-ε)*(Fintype.card (HalfPathVertex t N):ℝ) ≤ gammaK (halfPathFamily t N) k := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((B:ℝ)+(t:ℝ)/(2*ε))
  have hb : (B:ℝ)<N := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hN
  have he : (t:ℝ)/(2*ε)<N := lt_of_le_of_lt (le_add_of_nonneg_left (Nat.cast_nonneg B)) hN
  have hm : (t:ℝ)<(N:ℝ)*(2*ε) := (div_lt_iff₀ (by positivity)).mp he
  have hbN : B≤N := by exact_mod_cast hb.le
  refine ⟨N,?_,?_⟩
  · rw [halfPathFamily_card]; omega
  · rw [halfPathFamily_card,halfPathFamily_gammaK]
    push_cast
    nlinarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) t)]

/-- No coefficient below two can hold even on arbitrarily large graphs
arbitrarily close to half order, for the genuine k-half equality target. -/
theorem halfPathFamily_near_half_coefficient_lower (k : ℕ) (c ε : ℝ)
    (hc : c<2) (hε : 0<ε) (B T : ℕ) :
    ∃ t N : ℕ, max 1 T ≤ t ∧ B ≤ Fintype.card (HalfPathVertex t N) ∧
      (1/2-ε)*(Fintype.card (HalfPathVertex t N):ℝ) ≤ gammaK (halfPathFamily t N) k ∧
      halfDeficit (halfPathFamily t N) k = (t:ℝ)/2 ∧
      ∀ X : Finset (HalfPathVertex t N),
        NoIsolates ((halfPathFamily t N).induce {v | v ∉ X}) →
        (gammaK ((halfPathFamily t N).induce {v | v ∉ X}) k : ℝ) =
          (Fintype.card {v // v ∉ X} : ℝ)/2 →
        c*halfDeficit (halfPathFamily t N) k < (X.card:ℝ) := by
  let t := max 1 T
  obtain ⟨N,hB,hNear⟩ := halfPathFamily_exists_near_half_padding t k ε hε B
  refine ⟨t,N,le_rfl,hB,hNear,halfPathFamily_deficit t N k,?_⟩
  intro X hn he
  obtain ⟨_,_,_,_,hl⟩ := halfPathFamily_minimum_equality_deletion t N k
  have hlow : (t:ℝ)≤X.card := by exact_mod_cast hl X hn he
  have hpos : (0:ℝ)<t := by exact_mod_cast (show 0<t by dsimp [t]; omega)
  rw [halfPathFamily_deficit]
  nlinarith

end DirectionA
