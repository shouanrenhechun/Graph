import DirectionA.PropertyDeficitTransfer

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every feasible actual domination minimum is at most the graph order. -/
theorem gamma_le_order (G : SimpleGraph V) (P : Finset V → Prop)
    (hf : ∃ D, Dominates G D ∧ P D) : gamma G P hf≤Fintype.card V := by
  obtain ⟨D,_,_,hc⟩ := gamma_spec G P hf
  rw [← hc]
  exact card_le_univ D

theorem dominates_edgeless_iff (D : Finset V) :
    Dominates (⊥ : SimpleGraph V) D ↔ D=univ := by
  constructor
  · intro h
    apply eq_univ_of_forall
    intro v
    by_contra hv
    obtain ⟨u,_,huv⟩ := h v hv
    exact huv.elim
  · rintro rfl v hv
    exact (hv (mem_univ _)).elim

/-- All vertices are forced on an edgeless graph, for any feasible property. -/
theorem gamma_edgeless_eq_order (P : Finset V → Prop)
    (hf : ∃ D, Dominates (⊥ : SimpleGraph V) D ∧ P D) :
    gamma (⊥ : SimpleGraph V) P hf=Fintype.card V := by
  obtain ⟨D,hD,_,hc⟩ := gamma_spec (⊥ : SimpleGraph V) P hf
  have he := (dominates_edgeless_iff D).mp hD
  simpa only [he,card_univ] using hc.symm

/-- Positive order and an upper degree bound; isolated vertices are allowed. -/
def AdmissibleWithIsolates (Δ : ℕ) (K : FiniteGraph) : Prop :=
  0<Fintype.card K.Vertex ∧ MaxDegreeLE K.graph Δ

noncomputable def ratioSetWithIsolates (Δ : ℕ) (γ : FiniteGraph → ℕ) : Set ℝ :=
  {x | ∃ K : FiniteGraph, AdmissibleWithIsolates Δ K ∧ x=(γ K:ℝ)/Fintype.card K.Vertex}

noncomputable def cPropertyWithIsolates (Δ k : ℕ) (P : PropertyFamily)
    (hL : ContainsDegenerate k P) : ℝ :=
  sSup (ratioSetWithIsolates Δ (gammaP k P hL))

def edgelessFiniteGraph (n : ℕ) : FiniteGraph :=
  ⟨Fin n,inferInstance,inferInstance,⊥⟩

theorem edgelessFiniteGraph_card (n : ℕ) : Fintype.card (edgelessFiniteGraph n).Vertex=n := by
  change Fintype.card (Fin n)=n
  exact Fintype.card_fin n

theorem edgelessFiniteGraph_admissible (n Δ : ℕ) (hn : 0<n) :
    AdmissibleWithIsolates Δ (edgelessFiniteGraph n) := by
  refine ⟨by simpa only [edgelessFiniteGraph_card] using hn,?_⟩
  intro v
  change degreeIn (⊥ : SimpleGraph (Fin n)) univ v≤Δ
  have he : neighbors (⊥ : SimpleGraph (Fin n)) univ v=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    exact (mem_filter.mp hw).2
  change (neighbors (⊥ : SimpleGraph (Fin n)) univ v).card≤Δ
  rw [he,card_empty]
  exact Nat.zero_le Δ

theorem edgelessFiniteGraph_property_ratio (n k : ℕ) (hn : 0<n)
    (P : PropertyFamily) (hL : ContainsDegenerate k P) :
    (gammaP k P hL (edgelessFiniteGraph n):ℝ)/Fintype.card (edgelessFiniteGraph n).Vertex=1 := by
  have hg := gamma_edgeless_eq_order (P (edgelessFiniteGraph n))
    (property_feasible k P hL (edgelessFiniteGraph n))
  change gammaP k P hL (edgelessFiniteGraph n)=Fintype.card (edgelessFiniteGraph n).Vertex at hg
  rw [hg,edgelessFiniteGraph_card]
  exact div_self (by exact_mod_cast hn.ne')

theorem property_ratio_with_isolates_le_one (Δ k : ℕ) (P : PropertyFamily)
    (hL : ContainsDegenerate k P) (K : FiniteGraph) (hK : AdmissibleWithIsolates Δ K) :
    (gammaP k P hL K:ℝ)/Fintype.card K.Vertex≤1 := by
  have hn : (0:ℝ)<Fintype.card K.Vertex := by exact_mod_cast hK.1
  have hg : (gammaP k P hL K:ℝ)≤Fintype.card K.Vertex := by
    exact_mod_cast gamma_le_order K.graph (P K) (property_feasible k P hL K)
  exact (div_le_one hn).mpr hg

theorem one_mem_ratioSetWithIsolates (Δ k : ℕ) (P : PropertyFamily)
    (hL : ContainsDegenerate k P) : 1 ∈ ratioSetWithIsolates Δ (gammaP k P hL) := by
  exact ⟨edgelessFiniteGraph 1,edgelessFiniteGraph_admissible 1 Δ (by omega),
    (edgelessFiniteGraph_property_ratio 1 k (by omega) P hL).symm⟩

/-- The paper's isolates-permitted boundary: an actual supremum over all
finite vertex types is1 and is attained, for every degree bound including0.
Only the lower sandwich inclusion is used. -/
theorem cPropertyWithIsolates_eq_one (Δ k : ℕ) (P : PropertyFamily)
    (hL : ContainsDegenerate k P) : cPropertyWithIsolates Δ k P hL=1 := by
  have hmem := one_mem_ratioSetWithIsolates Δ k P hL
  have hu : ∀ x ∈ ratioSetWithIsolates Δ (gammaP k P hL), x≤1 := by
    rintro x ⟨K,hK,rfl⟩
    exact property_ratio_with_isolates_le_one Δ k P hL K hK
  apply le_antisymm
  · exact csSup_le ⟨1,hmem⟩ hu
  · exact le_csSup ⟨1,hu⟩ hmem

noncomputable def cDegenerateWithIsolates (Δ k : ℕ) : ℝ :=
  cPropertyWithIsolates Δ k (degenerateFamily k) (fun _ _ h => h)

theorem cDegenerateWithIsolates_eq_one (Δ k : ℕ) : cDegenerateWithIsolates Δ k=1 :=
  cPropertyWithIsolates_eq_one Δ k (degenerateFamily k) (fun _ _ h => h)

/-- The extremal ratio1 is already attained at every prescribed positive order. -/
theorem exists_arbitrarily_large_isolates_sharp_graph (Δ k B : ℕ) (P : PropertyFamily)
    (hL : ContainsDegenerate k P) :
    ∃ K : FiniteGraph, B≤Fintype.card K.Vertex ∧ AdmissibleWithIsolates Δ K ∧
      (gammaP k P hL K:ℝ)/Fintype.card K.Vertex=1 := by
  let n := max 1 B
  have hn : 0<n := by dsimp [n]; omega
  exact ⟨edgelessFiniteGraph n,by rw [edgelessFiniteGraph_card]; exact le_max_right 1 B,
    edgelessFiniteGraph_admissible n Δ hn,
    edgelessFiniteGraph_property_ratio n k hn P hL⟩

end DirectionA
