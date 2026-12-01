import DirectionA.StabilityTableCertificates

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The ten degree bounds printed in the paper's A3.7 table. -/
def stabilityTableDegree : Fin 10 → ℕ := ![6,7,8,9,10,11,12,15,20,30]

noncomputable def stabilityTableConstant : Fin 10 → ℝ :=
  ![43200/7,21420,14280,40320,33600,81585,4032000/19,294840,45220032/31,7890760800/539]

def stabilityTableInteger : Fin 10 → ℕ :=
  ![6172,21420,14280,40320,33600,81585,212211,294840,1458711,14639631]

theorem stabilityTable_large (i : Fin 10) : 2*1+4≤stabilityTableDegree i := by
  fin_cases i <;> norm_num [stabilityTableDegree]

/-- All ten entries identify the real parameter constant from the complete
finite type domains, not merely a numerical upper bound. -/
theorem stabilityTable_exact (i : Fin 10) (hlarge : 2*1+4≤stabilityTableDegree i) :
    exactStabilityConstant (stabilityTableDegree i) 1 hlarge=stabilityTableConstant i := by
  fin_cases i <;> norm_num only [stabilityTableDegree,stabilityTableConstant,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Fin.isValue] <;> first
  | exact exactStabilityConstant_six_one _
  | exact exactStabilityConstant_table_7_one _
  | exact exactStabilityConstant_table_8_one _
  | exact exactStabilityConstant_table_9_one _
  | exact exactStabilityConstant_table_10_one _
  | exact exactStabilityConstant_table_11_one _
  | exact exactStabilityConstant_table_12_one _
  | exact exactStabilityConstant_table_15_one _
  | exact exactStabilityConstant_table_20_one _
  | exact exactStabilityConstant_table_30_one _

/-- The displayed integer is exactly the upward rounding of its rational
coefficient, including rows whose rational value is already integral. -/
theorem stabilityTable_integer_rounding (i : Fin 10) :
    (stabilityTableInteger i:ℝ)-1<stabilityTableConstant i ∧
      stabilityTableConstant i≤(stabilityTableInteger i:ℝ) := by
  fin_cases i <;> norm_num [stabilityTableInteger,stabilityTableConstant]

theorem exists_corona_deletion_stabilityTable (G : SimpleGraph V) (i : Fin 10)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G (stabilityTableDegree i)) :
    ∃ X : Finset V, (X.card:ℝ)≤stabilityTableConstant i*deficit G (stabilityTableDegree i) 1 ∧
      ∀ x : {v // v ∉ X},
        ∃ m a : ℕ, a ∈ optimalParameters (stabilityTableDegree i) 1 ∧ m+a=stabilityTableDegree i+1 ∧
          Nonempty (corona m a ≃g
            (G.induce {v | v ∉ X}).induce {y | (G.induce {v | v ∉ X}).Reachable x y}) := by
  obtain ⟨X,hX,hm⟩ := exists_corona_deletion_exact G (stabilityTableDegree i) 1 hno hMax
    (stabilityTable_large i)
  rw [stabilityTable_exact] at hX
  exact ⟨X,hX,hm⟩

theorem exists_corona_deletion_stabilityTable_integer (G : SimpleGraph V) (i : Fin 10)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G (stabilityTableDegree i)) :
    ∃ X : Finset V, (X.card:ℝ)≤(stabilityTableInteger i:ℝ)*deficit G (stabilityTableDegree i) 1 ∧
      ∀ x : {v // v ∉ X},
        ∃ m a : ℕ, a ∈ optimalParameters (stabilityTableDegree i) 1 ∧ m+a=stabilityTableDegree i+1 ∧
          Nonempty (corona m a ≃g
            (G.induce {v | v ∉ X}).induce {y | (G.induce {v | v ∉ X}).Reachable x y}) := by
  obtain ⟨X,hX,hm⟩ := exists_corona_deletion_stabilityTable G i hno hMax
  exact ⟨X,hX.trans (mul_le_mul_of_nonneg_right (stabilityTable_integer_rounding i).2
    (deficit_nonneg _ _ hno hMax)),hm⟩

theorem near_equality_corona_deletion_stabilityTable (G : SimpleGraph V) (i : Fin 10)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G (stabilityTableDegree i)) (ε : ℝ)
    (hnear : (constant (stabilityTableDegree i) 1-ε)*Fintype.card V≤(gammaK G 1:ℝ)) :
    ∃ X : Finset V, (X.card:ℝ)≤stabilityTableConstant i*ε*Fintype.card V ∧
      ∀ x : {v // v ∉ X},
        ∃ m a : ℕ, a ∈ optimalParameters (stabilityTableDegree i) 1 ∧ m+a=stabilityTableDegree i+1 ∧
          Nonempty (corona m a ≃g
            (G.induce {v | v ∉ X}).induce {y | (G.induce {v | v ∉ X}).Reachable x y}) := by
  obtain ⟨X,hX,hm⟩ := near_equality_corona_deletion_exact G (stabilityTableDegree i) 1 hno hMax
    (stabilityTable_large i) ε hnear
  rw [stabilityTable_exact] at hX
  exact ⟨X,hX,hm⟩

end DirectionA
