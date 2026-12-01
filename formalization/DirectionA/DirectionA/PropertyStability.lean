import DirectionA.PropertyDeficitTransfer
import DirectionA.ExactCoronaStability
import DirectionA.NoncriticalHalfDeletion
import DirectionA.CubicFinalStability
import DirectionA.HalfRangeClassification

namespace DirectionA
open Finset ForestBipartite DominationTransfer
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Actual deletion for P; only inclusion of k-degenerate sets is needed.
The output is the same genuine component structure as for gammaK. -/
theorem exists_property_corona_deletion (G : SimpleGraph V) (Δ k : ℕ)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G Δ) (hlarge : 2*k+4 ≤ Δ)
    (P : Finset V → Prop) (hL : ∀ D, DegenerateOn G k D → P D)
    (hf : ∃ D, Dominates G D ∧ P D) :
    ∃ X : Finset V, (X.card:ℝ) ≤ (exactStabilityConstant Δ k hlarge)*propertyDeficit G (constant Δ k) P hf ∧
      ∀ x : {v // v ∉ X},
        ∃ m a : ℕ, a ∈ optimalParameters Δ k ∧ m+a=Δ+1 ∧
          Nonempty (corona m a ≃g (G.induce {v | v ∉ X}).induce
            {y | (G.induce {v | v ∉ X}).Reachable x y}) := by
  obtain ⟨X,hX,hm⟩ := exists_corona_deletion_exact G Δ k hno hMax hlarge
  have hC : 0 ≤ (exactStabilityConstant Δ k hlarge) := exactStabilityConstant_nonneg Δ k hlarge
  exact ⟨X,hX.trans (mul_le_mul_of_nonneg_left (deficit_le_propertyDeficit G Δ k P hL hf) hC),hm⟩

theorem near_equality_property_corona_deletion (G : SimpleGraph V) (Δ k : ℕ)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G Δ) (hlarge : 2*k+4 ≤ Δ)
    (P : Finset V → Prop) (hL : ∀ D, DegenerateOn G k D → P D)
    (hf : ∃ D, Dominates G D ∧ P D) (ε : ℝ)
    (hnear : ((constant Δ k)-ε)*(Fintype.card V:ℝ) ≤ gamma G P hf) :
    ∃ X : Finset V, (X.card:ℝ) ≤ (exactStabilityConstant Δ k hlarge)*ε*Fintype.card V ∧
      ∀ x : {v // v ∉ X},
        ∃ m a : ℕ, a ∈ optimalParameters Δ k ∧ m+a=Δ+1 ∧
          Nonempty (corona m a ≃g (G.induce {v | v ∉ X}).induce
            {y | (G.induce {v | v ∉ X}).Reachable x y}) := by
  obtain ⟨X,hX,hm⟩ := exists_property_corona_deletion G Δ k hno hMax hlarge P hL hf
  have hC : 0 ≤ (exactStabilityConstant Δ k hlarge) := exactStabilityConstant_nonneg Δ k hlarge
  refine ⟨X,hX.trans ?_,hm⟩
  have h := mul_le_mul_of_nonneg_left (propertyDeficit_le_epsilon G (constant Δ k) ε P hf hnear) hC
  simpa only [mul_assoc] using h

/-- Actual deletion for P; only inclusion of k-degenerate sets is needed.
The output is the same genuine component structure as for gammaK. -/
theorem exists_property_noncritical_deletion (G : SimpleGraph V) (Δ k : ℕ)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G Δ) (hΔ : 1 ≤ Δ) (hhalf : Δ ≤ 2*k+2)
    (P : Finset V → Prop) (hL : ∀ D, DegenerateOn G k D → P D)
    (hf : ∃ D, Dominates G D ∧ P D) :
    ∃ X : Finset V, (X.card:ℝ) ≤ (6*((Δ:ℝ)-1))*propertyDeficit G (1/2) P hf ∧
      HalfModelAfterDeletion G X Δ := by
  obtain ⟨X,hX,hm⟩ := exists_half_range_noncritical_deletion G Δ k hno hMax hΔ hhalf
  have hC : 0 ≤ (6*((Δ:ℝ)-1)) := by
    have hh : (1:ℝ) ≤ Δ := by exact_mod_cast hΔ
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr hh)
  exact ⟨X,hX.trans (mul_le_mul_of_nonneg_left (halfDeficit_le_propertyDeficit G k P hL hf) hC),hm⟩

theorem near_equality_property_noncritical_deletion (G : SimpleGraph V) (Δ k : ℕ)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G Δ) (hΔ : 1 ≤ Δ) (hhalf : Δ ≤ 2*k+2)
    (P : Finset V → Prop) (hL : ∀ D, DegenerateOn G k D → P D)
    (hf : ∃ D, Dominates G D ∧ P D) (ε : ℝ)
    (hnear : ((1/2)-ε)*(Fintype.card V:ℝ) ≤ gamma G P hf) :
    ∃ X : Finset V, (X.card:ℝ) ≤ (6*((Δ:ℝ)-1))*ε*Fintype.card V ∧
      HalfModelAfterDeletion G X Δ := by
  obtain ⟨X,hX,hm⟩ := exists_property_noncritical_deletion G Δ k hno hMax hΔ hhalf P hL hf
  have hC : 0 ≤ (6*((Δ:ℝ)-1)) := by
    have hh : (1:ℝ) ≤ Δ := by exact_mod_cast hΔ
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr hh)
  refine ⟨X,hX.trans ?_,hm⟩
  have h := mul_le_mul_of_nonneg_left (propertyDeficit_le_epsilon G (1/2) ε P hf hnear) hC
  simpa only [mul_assoc] using h

/-- Actual deletion for P; only inclusion of k-degenerate sets is needed.
The output is the same genuine component structure as for gammaK. -/
theorem exists_property_critical_deletion (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G (2*k+3))
    (P : Finset V → Prop) (hL : ∀ D, DegenerateOn G k D → P D)
    (hf : ∃ D, Dominates G D ∧ P D) :
    ∃ X : Finset V, (X.card:ℝ) ≤ (criticalStabilityCoefficient k)*propertyDeficit G (1/2) P hf ∧
      ∀ x : {v // v ∉ X}, CriticalComponentModel ((G.induce {v | v ∉ X}).induce
        {y | (G.induce {v | v ∉ X}).Reachable x y}) k := by
  obtain ⟨X,hX,hm⟩ := exists_critical_model_deletion G k hk hno hMax
  have hC : 0 ≤ (criticalStabilityCoefficient k) := criticalStabilityCoefficient_nonneg k
  exact ⟨X,hX.trans (mul_le_mul_of_nonneg_left (halfDeficit_le_propertyDeficit G k P hL hf) hC),hm⟩

theorem near_equality_property_critical_deletion (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G (2*k+3))
    (P : Finset V → Prop) (hL : ∀ D, DegenerateOn G k D → P D)
    (hf : ∃ D, Dominates G D ∧ P D) (ε : ℝ)
    (hnear : ((1/2)-ε)*(Fintype.card V:ℝ) ≤ gamma G P hf) :
    ∃ X : Finset V, (X.card:ℝ) ≤ (criticalStabilityCoefficient k)*ε*Fintype.card V ∧
      ∀ x : {v // v ∉ X}, CriticalComponentModel ((G.induce {v | v ∉ X}).induce
        {y | (G.induce {v | v ∉ X}).Reachable x y}) k := by
  obtain ⟨X,hX,hm⟩ := exists_property_critical_deletion G k hk hno hMax P hL hf
  have hC : 0 ≤ (criticalStabilityCoefficient k) := criticalStabilityCoefficient_nonneg k
  refine ⟨X,hX.trans ?_,hm⟩
  have h := mul_le_mul_of_nonneg_left (propertyDeficit_le_epsilon G (1/2) ε P hf hnear) hC
  simpa only [mul_assoc] using h

/-- Actual deletion for P; only inclusion of k-degenerate sets is needed.
The output is the same genuine component structure as for gammaK. -/
theorem exists_property_cubic_deletion (G : SimpleGraph V) (hno : NoIsolates G) (hMax : MaxDegreeLE G 3)
    (P : Finset V → Prop) (hL : ∀ D, DegenerateOn G 0 D → P D)
    (hf : ∃ D, Dominates G D ∧ P D) :
    ∃ X : Finset V, (X.card:ℝ) ≤ (60)*propertyDeficit G (1/2) P hf ∧
      ∀ x : {v // v ∉ X}, CubicIndependentModel ((G.induce {v | v ∉ X}).induce
        {y | (G.induce {v | v ∉ X}).Reachable x y}) := by
  obtain ⟨X,hX,hm⟩ := exists_cubic_independent_model_deletion G hno hMax
  have hC : (0:ℝ) ≤ 60 := by norm_num
  exact ⟨X,hX.trans (mul_le_mul_of_nonneg_left (halfDeficit_le_propertyDeficit G 0 P hL hf) hC),hm⟩

theorem near_equality_property_cubic_deletion (G : SimpleGraph V) (hno : NoIsolates G) (hMax : MaxDegreeLE G 3)
    (P : Finset V → Prop) (hL : ∀ D, DegenerateOn G 0 D → P D)
    (hf : ∃ D, Dominates G D ∧ P D) (ε : ℝ)
    (hnear : ((1/2)-ε)*(Fintype.card V:ℝ) ≤ gamma G P hf) :
    ∃ X : Finset V, (X.card:ℝ) ≤ (60)*ε*Fintype.card V ∧
      ∀ x : {v // v ∉ X}, CubicIndependentModel ((G.induce {v | v ∉ X}).induce
        {y | (G.induce {v | v ∉ X}).Reachable x y}) := by
  obtain ⟨X,hX,hm⟩ := exists_property_cubic_deletion G hno hMax P hL hf
  have hC : (0:ℝ) ≤ 60 := by norm_num
  refine ⟨X,hX.trans ?_,hm⟩
  have h := mul_le_mul_of_nonneg_left (propertyDeficit_le_epsilon G (1/2) ε P hf hnear) hC
  simpa only [mul_assoc] using h

/-- One coefficient across the whole half range, retaining the improved
noncritical, independent-cubic and positive-k critical constants. -/
noncomputable def halfRangeStabilityCoefficient (Δ k : ℕ) : ℝ :=
  if Δ ≤ 2*k+2 then 6*((Δ:ℝ)-1)
  else if k=0 then 60 else criticalStabilityCoefficient k

theorem halfRangeStabilityCoefficient_nonneg (Δ k : ℕ) (hΔ : 1 ≤ Δ) :
    0 ≤ halfRangeStabilityCoefficient Δ k := by
  have hh : (1:ℝ) ≤ Δ := by exact_mod_cast hΔ
  unfold halfRangeStabilityCoefficient
  split_ifs <;> first | positivity | exact criticalStabilityCoefficient_nonneg k

/-- All half-range parameters in one actual deletion theorem. No closure
assumptions on P, and not even the upper clique-free inclusion, are needed
for this structural stability conclusion. -/
theorem exists_property_half_range_deletion (G : SimpleGraph V) (Δ k : ℕ)
    (hΔ : 1 ≤ Δ) (hhalf : Δ ≤ 2*k+3) (hno : NoIsolates G) (hMax : MaxDegreeLE G Δ)
    (P : Finset V → Prop) (hL : ∀ D, DegenerateOn G k D → P D)
    (hf : ∃ D, Dominates G D ∧ P D) :
    ∃ X : Finset V, (X.card:ℝ) ≤
        halfRangeStabilityCoefficient Δ k * propertyDeficit G (1/2) P hf ∧
      ∀ x : {v // v ∉ X}, HalfRangeComponentModel ((G.induce {v | v ∉ X}).induce
        {y | (G.induce {v | v ∉ X}).Reachable x y}) Δ k := by
  by_cases hn : Δ ≤ 2*k+2
  · simpa only [halfRangeStabilityCoefficient,HalfRangeComponentModel,if_pos hn,
      HalfModelAfterDeletion] using
      exists_property_noncritical_deletion G Δ k hno hMax hΔ hn P hL hf
  · have hd : Δ=2*k+3 := by omega
    subst Δ
    by_cases hk : k=0
    · subst k
      simpa [halfRangeStabilityCoefficient,HalfRangeComponentModel] using
        exists_property_cubic_deletion G hno hMax P hL hf
    · simpa only [halfRangeStabilityCoefficient,HalfRangeComponentModel,if_neg hn,if_neg hk] using
        exists_property_critical_deletion G k (by omega) hno hMax P hL hf

theorem near_equality_property_half_range_deletion (G : SimpleGraph V) (Δ k : ℕ)
    (hΔ : 1 ≤ Δ) (hhalf : Δ ≤ 2*k+3) (hno : NoIsolates G) (hMax : MaxDegreeLE G Δ)
    (P : Finset V → Prop) (hL : ∀ D, DegenerateOn G k D → P D)
    (hf : ∃ D, Dominates G D ∧ P D) (ε : ℝ)
    (hnear : (1/2-ε)*(Fintype.card V:ℝ) ≤ gamma G P hf) :
    ∃ X : Finset V, (X.card:ℝ) ≤ halfRangeStabilityCoefficient Δ k*ε*Fintype.card V ∧
      ∀ x : {v // v ∉ X}, HalfRangeComponentModel ((G.induce {v | v ∉ X}).induce
        {y | (G.induce {v | v ∉ X}).Reachable x y}) Δ k := by
  obtain ⟨X,hX,hm⟩ := exists_property_half_range_deletion G Δ k hΔ hhalf hno hMax P hL hf
  refine ⟨X,hX.trans ?_,hm⟩
  have h := mul_le_mul_of_nonneg_left (propertyDeficit_le_epsilon G (1/2) ε P hf hnear)
    (halfRangeStabilityCoefficient_nonneg Δ k hΔ)
  simpa only [mul_assoc] using h

end DirectionA
