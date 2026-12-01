import DirectionA.CoronaEqualityComponents

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
attribute [local instance] componentFintype componentVertexFintype

def AboveHalfVertex (m a : ℕ) : ℕ → ℕ → Type
  | 0, t => Fin t × Bool
  | N+1, t => CoronaVertex m a ⊕ AboveHalfVertex m a N t

instance aboveHalfVertexFintype (m a : ℕ) : (N t : ℕ) → Fintype (AboveHalfVertex m a N t)
  | 0, t => inferInstanceAs (Fintype (Fin t × Bool))
  | N+1, t => by
    letI := aboveHalfVertexFintype m a N t
    exact inferInstanceAs (Fintype (CoronaVertex m a ⊕ AboveHalfVertex m a N t))

instance aboveHalfVertexDecidableEq (m a : ℕ) : (N t : ℕ) → DecidableEq (AboveHalfVertex m a N t)
  | 0, t => inferInstanceAs (DecidableEq (Fin t × Bool))
  | N+1, t => by
    letI := aboveHalfVertexDecidableEq m a N t
    exact inferInstanceAs (DecidableEq (CoronaVertex m a ⊕ AboveHalfVertex m a N t))

/-- N complete-core coronas, together with t independent edges. -/
def aboveHalfFamily (m a : ℕ) : (N t : ℕ) → SimpleGraph (AboveHalfVertex m a N t)
  | 0, t => matchingPadding t
  | N+1, t => corona m a ⊕g aboveHalfFamily m a N t

theorem aboveHalfFamily_card (m a N t : ℕ) :
    Fintype.card (AboveHalfVertex m a N t) = N*(m*(a+1))+2*t := by
  induction N with
  | zero => change Fintype.card (Fin t × Bool) = _; simp [Nat.mul_comm]
  | succ N ih =>
    change Fintype.card (CoronaVertex m a ⊕ AboveHalfVertex m a N t) = _
    rw [Fintype.card_sum,corona_order,ih]
    ring

theorem aboveHalfFamily_no_isolates (m a N t : ℕ) (ha : 1≤a) :
    NoIsolates (aboveHalfFamily m a N t) := by
  induction N with
  | zero => exact matchingPadding_no_isolates t
  | succ N ih => exact noIsolates_disjoint_sum _ _ (corona_no_isolates m a ha) ih

theorem optimal_corona_maxDegree (Δ k a : ℕ) (hlarge : 2*k+4≤Δ)
    (ha : a ∈ optimalParameters Δ k) : MaxDegreeLE (corona (Δ-a+1) a) Δ := by
  have hab := optimal_parameter_bounds Δ k a hlarge ha
  have hm : 2≤Δ-a+1 := by omega
  exact fun v => ((corona_max_degree (Δ-a+1) a hm).1 v).trans (by omega)

theorem aboveHalfFamily_maxDegree (Δ k a N t : ℕ) (hlarge : 2*k+4≤Δ)
    (ha : a ∈ optimalParameters Δ k) : MaxDegreeLE (aboveHalfFamily (Δ-a+1) a N t) Δ := by
  induction N with
  | zero => exact fun v => (matchingPadding_maxDegree t v).trans (by omega)
  | succ N ih => exact maxDegree_disjoint_sum _ _ Δ (optimal_corona_maxDegree Δ k a hlarge ha) ih

theorem aboveHalfFamily_gammaK (m a N t k : ℕ) :
    gammaK (aboveHalfFamily m a N t) k = N*gammaK (corona m a) k+t := by
  induction N with
  | zero =>
    let iBase : Fintype (Fin t × Bool) := inferInstance
    let dBase : DecidableEq (Fin t × Bool) := inferInstance
    have hb (i : Fintype (Fin t × Bool)) (d : DecidableEq (Fin t × Bool)) :
        @gammaK (Fin t × Bool) i d (matchingPadding t) k=t := by
      rw [show i=iBase from Subsingleton.elim _ _,show d=dBase from Subsingleton.elim _ _]
      exact matchingPadding_gammaK t k
    simp only [Nat.zero_mul,Nat.zero_add]
    exact hb _ _
  | succ N ih =>
    change gammaK (corona m a ⊕g aboveHalfFamily m a N t) k = _
    rw [gammaK_disjoint_sum,ih]
    ring

theorem aboveHalfFamily_optimal_gammaK (Δ k a N t : ℕ) (hlarge : 2*k+4≤Δ)
    (ha : a ∈ optimalParameters Δ k) :
    gammaK (aboveHalfFamily (Δ-a+1) a N t) k =
      N*(k+1+a*((Δ-a+1)-k-1))+t := by
  have hb := optimal_parameter_bounds Δ k a hlarge ha
  have hg : gammaK (corona (Δ-a+1) a) k = k+1+a*((Δ-a+1)-k-1) :=
    corona_gamma _ a k (by omega) (by omega) _ (fun _ h => h)
      (fun _ h => degenerate_cliqueBound h) (exists_degenerate_dominating _ k)
  rw [aboveHalfFamily_gammaK,hg]

theorem aboveHalfFamily_deficit (Δ k a N t : ℕ) (hlarge : 2*k+4≤Δ)
    (ha : a ∈ optimalParameters Δ k) :
    deficit (aboveHalfFamily (Δ-a+1) a N t) Δ k = (t:ℝ)*(2*constant Δ k-1) := by
  have he := optimal_corona_equality Δ k a hlarge ha
  unfold deficit at he ⊢
  rw [corona_order] at he
  rw [aboveHalfFamily_card,aboveHalfFamily_gammaK]
  push_cast at he ⊢
  rw [show (gammaK (corona (Δ-a+1) a) k:ℝ) =
    constant Δ k*((Δ-a+1:ℕ):ℝ)*((a:ℝ)+1) by push_cast; nlinarith]
  push_cast
  ring

theorem aboveHalfFamily_deletionDistance (Δ k a N t : ℕ) (hlarge : 2*k+4≤Δ)
    (ha : a ∈ optimalParameters Δ k) :
    extremalDeletionDistance (aboveHalfFamily (Δ-a+1) a N t) Δ k=2*t := by
  induction N with
  | zero =>
    let iBase : Fintype (Fin t × Bool) := inferInstance
    let dBase : DecidableEq (Fin t × Bool) := inferInstance
    have hb (i : Fintype (Fin t × Bool)) (d : DecidableEq (Fin t × Bool)) :
        @extremalDeletionDistance (Fin t × Bool) i d (matchingPadding t) Δ k=2*t := by
      rw [show i=iBase from Subsingleton.elim _ _,show d=dBase from Subsingleton.elim _ _]
      exact matchingPadding_extremal_distance t Δ k hlarge
    exact hb _ _
  | succ N ih =>
    change extremalDeletionDistance (corona (Δ-a+1) a ⊕g aboveHalfFamily (Δ-a+1) a N t) Δ k=_
    rw [extremalDeletionDistance_disjoint_sum _ _ Δ k (optimal_corona_maxDegree Δ k a hlarge ha)
      (aboveHalfFamily_maxDegree Δ k a N t hlarge ha)]
    rw [extremalDeletionDistance_zero _ Δ k (corona_no_isolates _ _ (by
      have hb := optimal_parameter_bounds Δ k a hlarge ha; omega))
      (optimal_corona_equality Δ k a hlarge ha),ih, Nat.zero_add]

theorem aboveHalfFamily_minimum_model_deletion (Δ k a N t : ℕ) (hlarge : 2*k+4≤Δ)
    (ha : a ∈ optimalParameters Δ k) :
    ∃ X : Finset (AboveHalfVertex (Δ-a+1) a N t), X.card=2*t ∧
      (∀ c : ((aboveHalfFamily (Δ-a+1) a N t).induce {v | v ∉ X}).ConnectedComponent,
        OptimalCoronaComponentModel c.toSimpleGraph Δ k) ∧
      ∀ Y : Finset (AboveHalfVertex (Δ-a+1) a N t),
        (∀ c : ((aboveHalfFamily (Δ-a+1) a N t).induce {v | v ∉ Y}).ConnectedComponent,
          OptimalCoronaComponentModel c.toSimpleGraph Δ k) → 2*t≤Y.card := by
  obtain ⟨X,hc,hX,hl⟩ := extremalDeletionDistance_corona_model_spec
    (aboveHalfFamily (Δ-a+1) a N t) Δ k hlarge (aboveHalfFamily_maxDegree Δ k a N t hlarge ha)
  rw [aboveHalfFamily_deletionDistance Δ k a N t hlarge ha] at hc hl
  exact ⟨X,hc,hX,hl⟩

theorem aboveHalfFamily_distance_deficit_ratio (Δ k a N t : ℕ) (hlarge : 2*k+4≤Δ)
    (ha : a ∈ optimalParameters Δ k) :
    (extremalDeletionDistance (aboveHalfFamily (Δ-a+1) a N t) Δ k:ℝ) =
      (2/(2*constant Δ k-1))*deficit (aboveHalfFamily (Δ-a+1) a N t) Δ k := by
  have hp : 0<2*constant Δ k-1 := by linarith [constant_gt_half Δ k hlarge]
  rw [aboveHalfFamily_deletionDistance Δ k a N t hlarge ha,
    aboveHalfFamily_deficit Δ k a N t hlarge ha]
  push_cast
  field_simp

theorem aboveHalfFamily_exists_near_equality_padding (Δ k a t : ℕ) (hlarge : 2*k+4≤Δ)
    (ha : a ∈ optimalParameters Δ k) (ε : ℝ) (hε : 0<ε) (B : ℕ) :
    ∃ N : ℕ, B ≤ Fintype.card (AboveHalfVertex (Δ-a+1) a N t) ∧
      (constant Δ k-ε)*(Fintype.card (AboveHalfVertex (Δ-a+1) a N t):ℝ) ≤
        gammaK (aboveHalfFamily (Δ-a+1) a N t) k := by
  have hp : 0<2*constant Δ k-1 := by linarith [constant_gt_half Δ k hlarge]
  have hb := optimal_parameter_bounds Δ k a hlarge ha
  have hM : 1≤(Δ-a+1)*(a+1) := by nlinarith [show 1≤Δ-a+1 by omega]
  obtain ⟨N,hN⟩ := exists_nat_gt ((B:ℝ)+(t:ℝ)*(2*constant Δ k-1)/ε)
  have hNB : (B:ℝ)<N := lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hN
  have hNt : (t:ℝ)*(2*constant Δ k-1)/ε<N :=
    lt_of_le_of_lt (le_add_of_nonneg_left (Nat.cast_nonneg B)) hN
  have hMul : (t:ℝ)*(2*constant Δ k-1)<(N:ℝ)*ε := (div_lt_iff₀ hε).mp hNt
  have hNat : B≤N := by exact_mod_cast hNB.le
  have hOrder : N≤Fintype.card (AboveHalfVertex (Δ-a+1) a N t) := by
    rw [aboveHalfFamily_card]
    nlinarith
  refine ⟨N,hNat.trans hOrder,?_⟩
  have hOrderR : (N:ℝ)≤Fintype.card (AboveHalfVertex (Δ-a+1) a N t) := by exact_mod_cast hOrder
  have hPay := mul_le_mul_of_nonneg_left hOrderR hε.le
  have hd := aboveHalfFamily_deficit Δ k a N t hlarge ha
  unfold deficit at hd
  nlinarith

theorem aboveHalfFamily_near_equality_coefficient_lower (Δ k a : ℕ) (hlarge : 2*k+4≤Δ)
    (ha : a ∈ optimalParameters Δ k) (c ε : ℝ)
    (hc : c<2/(2*constant Δ k-1)) (hε : 0<ε) (B T : ℕ) :
    ∃ t N : ℕ, max 1 T≤t ∧ B≤Fintype.card (AboveHalfVertex (Δ-a+1) a N t) ∧
      (constant Δ k-ε)*(Fintype.card (AboveHalfVertex (Δ-a+1) a N t):ℝ) ≤
        gammaK (aboveHalfFamily (Δ-a+1) a N t) k ∧
      deficit (aboveHalfFamily (Δ-a+1) a N t) Δ k=(t:ℝ)*(2*constant Δ k-1) ∧
      ∀ X : Finset (AboveHalfVertex (Δ-a+1) a N t),
        (∀ d : ((aboveHalfFamily (Δ-a+1) a N t).induce {v | v ∉ X}).ConnectedComponent,
          OptimalCoronaComponentModel d.toSimpleGraph Δ k) →
        c*deficit (aboveHalfFamily (Δ-a+1) a N t) Δ k<(X.card:ℝ) := by
  let t := max 1 T
  obtain ⟨N,hB,hNear⟩ := aboveHalfFamily_exists_near_equality_padding Δ k a t hlarge ha ε hε B
  refine ⟨t,N,le_rfl,hB,hNear,aboveHalfFamily_deficit Δ k a N t hlarge ha,?_⟩
  intro X hX
  obtain ⟨_,_,_,hl⟩ := aboveHalfFamily_minimum_model_deletion Δ k a N t hlarge ha
  have hlow : 2*(t:ℝ)≤X.card := by exact_mod_cast hl X hX
  have hp : 0<2*constant Δ k-1 := by linarith [constant_gt_half Δ k hlarge]
  have hcF : c*(2*constant Δ k-1)<2 := (lt_div_iff₀ hp).mp hc
  have ht : (0:ℝ)<t := by exact_mod_cast (show 0<t by dsimp [t]; omega)
  rw [aboveHalfFamily_deficit Δ k a N t hlarge ha]
  nlinarith

end DirectionA
