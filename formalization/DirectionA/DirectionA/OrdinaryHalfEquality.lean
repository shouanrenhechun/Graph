import DirectionA.NoncriticalHalfClassification

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ordinary_half_single_parts {G : SimpleGraph V} (K : Allocation G)
    (hhalf : ∀ D : Finset V, Dominates G D → Fintype.card V ≤ 2*D.card) :
    ∀ v ∈ K.C, (K.part v).card = 1 := by
  have hn : Fintype.card V = (∑ v ∈ K.C, ((K.part v).card-1)) + 2*K.C.card := by
    rw [K.vertex_count]
    have he : (∑ v ∈ K.C, ((K.part v).card+1)) = ∑ v ∈ K.C, (((K.part v).card-1)+2) := by
      apply sum_congr rfl
      intro v hv
      have ha := card_pos.mpr (K.part_nonempty v hv)
      omega
    rw [he,sum_add_distrib]
    simp [Nat.mul_comm]
  have hh := hhalf K.C K.dominates
  have hz : (∑ v ∈ K.C, ((K.part v).card-1)) = 0 := by omega
  intro v hv
  have hp := (Finset.sum_eq_zero_iff.mp hz) v hv
  have ha := card_pos.mpr (K.part_nonempty v hv)
  omega

theorem ordinary_half_exists_pairing (G : SimpleGraph V) (hno : NoIsolates G)
    (hhalf : ∀ D : Finset V, Dominates G D → Fintype.card V ≤ 2*D.card) :
    Nonempty (PerfectPairing G) := by
  obtain ⟨K⟩ := exists_allocation G hno
  exact allocation_single_parts_pairing K (ordinary_half_single_parts K hhalf)

theorem ordinary_half_gammaK (G : SimpleGraph V) (hno : NoIsolates G)
    (hhalf : ∀ D : Finset V, Dominates G D → Fintype.card V ≤ 2*D.card) (k : ℕ) :
    2*gammaK G k = Fintype.card V := by
  obtain ⟨M⟩ := ordinary_half_exists_pairing G hno hhalf
  obtain ⟨D,_,hd,hdeg,_,hc⟩ := pairing_forced_selection M k ∅ (degenerate_empty G k) (by simp)
  have hg : gammaK G k ≤ D.card :=
    gamma_le G (DegenerateOn G k) (exists_degenerate_dominating G k) hd hdeg
  obtain ⟨T,hT,_,hTc⟩ := gamma_spec G (DegenerateOn G k) (exists_degenerate_dominating G k)
  have hl := hhalf T hT
  change T.card = gammaK G k at hTc
  omega

theorem ordinary_half_model_classification (G : SimpleGraph V) (Δ : ℕ) (hΔ : 1 ≤ Δ)
    (hno : NoIsolates G) (hMax : MaxDegreeLE G Δ)
    (hhalf : ∀ D : Finset V, Dominates G D → Fintype.card V ≤ 2*D.card) :
    ∀ u, HalfComponentModel (G.induce {z | G.Reachable u z}) Δ := by
  obtain ⟨M⟩ := ordinary_half_exists_pairing G hno hhalf
  intro u
  letI : Fintype {z // G.Reachable u z} := Fintype.ofFinite _
  have hF := maxDegree_induce {z | G.Reachable u z} Δ hMax
  rcases ordinary_half_component_classification M hhalf u with hs | hl
  · obtain ⟨e⟩ := hs
    exact Or.inl ⟨square_iso_degree_bound e Δ hF,⟨e⟩⟩
  · obtain ⟨C,⟨e⟩⟩ := hl
    exact halfComponentModel_of_leaf_iso e Δ hΔ hF

end DirectionA
