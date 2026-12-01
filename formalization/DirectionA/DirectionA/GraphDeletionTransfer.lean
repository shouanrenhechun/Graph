import DirectionA.CriticalPurificationStructure

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Any feasible dominating set of an induced remainder extends using at most
all deleted vertices. Extension is restricted to the old set plus X. -/
theorem gammaK_after_deletion_upper (G : SimpleGraph V) (k : ℕ) (X : Finset V) :
    gammaK G k ≤ gammaK (G.induce {v | v ∉ X}) k + X.card := by
  let H := G.induce {v | v ∉ X}
  obtain ⟨D,hd,hdeg,hcard⟩ := gamma_spec H (DegenerateOn H k) (exists_degenerate_dominating H k)
  let S := D.image Subtype.val
  have hsdeg : DegenerateOn G k S :=
    degenerate_image H G Subtype.val Subtype.val_injective (fun _ _ => Iff.rfl) k D hdeg
  obtain ⟨A,hSA,hAR,hA,hdom⟩ := extend_property (DegenerateOn G k) (degenerate_closed G k)
    (S ∪ X) S subset_union_left hsdeg
  have hfull : Dominates G A := by
    intro v hvA
    by_cases hvX : v ∈ X
    · exact hdom v (mem_union_right _ hvX) hvA
    · have hvD : (⟨v,hvX⟩ : {v // v ∉ X}) ∉ D := by
        intro hh
        exact hvA (hSA (mem_image.mpr ⟨⟨v,hvX⟩,hh,rfl⟩))
      obtain ⟨w,hw,hwv⟩ := hd ⟨v,hvX⟩ hvD
      exact ⟨w.val,hSA (mem_image.mpr ⟨w,hw,rfl⟩),hwv⟩
  have hg : gammaK G k ≤ A.card :=
    gamma_le G (DegenerateOn G k) (exists_degenerate_dominating G k) hfull hA
  have hc := (card_le_card hAR).trans (card_union_le S X)
  have hS : S.card = D.card := card_image_of_injective _ Subtype.val_injective
  change D.card = gammaK (G.induce {v | v ∉ X}) k at hcard
  omega

theorem deletion_complement_card (X : Finset V) :
    Fintype.card {v // v ∉ X} + X.card = Fintype.card V := by
  have hc : Fintype.card {v // v ∉ X} = Fintype.card V-X.card := by
    rw [Fintype.card_subtype_compl (fun v : V => v ∈ X)]
    simp
  have hx := card_le_univ X
  omega

theorem halfDeficit_after_deletion (G : SimpleGraph V) (k : ℕ) (X : Finset V) :
    halfDeficit (G.induce {v | v ∉ X}) k ≤ halfDeficit G k + (X.card:ℝ)/2 := by
  have hg : (gammaK G k:ℝ) ≤ gammaK (G.induce {v | v ∉ X}) k + (X.card:ℝ) := by
    exact_mod_cast gammaK_after_deletion_upper G k X
  have hc : (Fintype.card ({v | v ∉ X} : Set V):ℝ) + X.card = Fintype.card V := by
    exact_mod_cast deletion_complement_card X
  unfold halfDeficit
  linarith

theorem owned_core_deletion_no_isolates {G : SimpleGraph V} (K : Allocation G)
    (T : Finset V) (hTC : T ⊆ K.C) : NoIsolates (G.induce {v | v ∉ ownedCoreDeletion K T}) := by
  intro v
  have hvCQ : v.val ∈ K.C ∪ K.Q := by rw [K.union_eq]; exact mem_univ _
  rcases mem_union.mp hvCQ with hvC | hvQ
  · have hvT : v.val ∉ T := fun hh => v.property (mem_union_left _ hh)
    obtain ⟨q,hq⟩ := K.part_nonempty v.val hvC
    have hqkeep : q ∉ ownedCoreDeletion K T := fun hh =>
      disjoint_left.mp (retained_part_disjoint_owned K T hTC hvC hvT) hq hh
    exact ⟨⟨q,hqkeep⟩,K.part_adj v.val hvC q hq⟩
  · obtain ⟨c,hc,hvc⟩ := exists_part_owner K hvQ
    have hcT : c ∉ T := fun hh => v.property (mem_union_right _ (mem_biUnion.mpr ⟨c,hh,hvc⟩))
    have hckeep : c ∉ ownedCoreDeletion K T := fun hh =>
      hcT ((ownedCoreDeletion_core_iff K T hTC hc).mp hh)
    exact ⟨⟨c,hckeep⟩,(K.part_adj c hc v.val hvc).symm⟩

/-- H.15 for the actual first-stage graph, with nonnegativity supplied by
its preserved allocation partners and inherited critical maximum degree. -/
theorem critical_purification_remaining_deficit {G : SimpleGraph V} (K : Allocation G)
    (k : ℕ) (hk : 1 ≤ k) (hK : IsLeastEdgeMinimumCore G K.C)
    (hMax : MaxDegreeLE G (2*k+3)) :
    NoIsolates (G.induce {v | v ∉ criticalPurificationDeletion K k}) ∧
      0 ≤ halfDeficit (G.induce {v | v ∉ criticalPurificationDeletion K k}) k ∧
      halfDeficit (G.induce {v | v ∉ criticalPurificationDeletion K k}) k ≤
        (1+criticalPurificationCoefficient k/2)*halfDeficit G k := by
  have hno : NoIsolates (G.induce {v | v ∉ criticalPurificationDeletion K k}) :=
    owned_core_deletion_no_isolates K _ (critical_purification_labels_subset K k)
  have hdegree := maxDegree_induce {v | v ∉ criticalPurificationDeletion K k} (2*k+3) hMax
  have hn := deficit_nonneg (2*k+3) k hno hdegree
  rw [deficit_eq_half (G := G.induce {v | v ∉ criticalPurificationDeletion K k}) (2*k+3) k (by omega)] at hn
  have hu := halfDeficit_after_deletion G k (criticalPurificationDeletion K k)
  have hx := critical_purification_deletion_budget K k hk hK hMax
  exact ⟨hno,hn,by nlinarith⟩

end DirectionA
