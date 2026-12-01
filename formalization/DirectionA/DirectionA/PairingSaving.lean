import DirectionA.HalfPerfectMatching

namespace DirectionA
open Finset ForestBipartite DominationTransfer
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem pairing_partial_card_avoiding {G : SimpleGraph V} (M : PerfectPairing G)
    (D R : Finset V) (hone : ∀ v ∈ D, M.mate v ∉ D)
    (havoid : Disjoint D R) (hclosed : ∀ v ∈ R, M.mate v ∈ R) :
    2 * D.card + R.card ≤ Fintype.card V := by
  classical
  have hdi : Disjoint D (D.image M.mate) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨v, hv, he⟩ := mem_image.mp hy
    exact hone v hv (he.symm ▸ hx)
  have hir : Disjoint (D.image M.mate) R := by
    apply disjoint_left.mpr
    intro x hx hr
    obtain ⟨v, hv, he⟩ := mem_image.mp hx
    have hm := hclosed x hr
    rw [← he, M.involutive v] at hm
    exact disjoint_left.mp havoid hv hm
  have hc := card_le_univ ((D ∪ D.image M.mate) ∪ R)
  rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨havoid, hir⟩),
    card_union_of_disjoint hdi, card_image_of_injective _ M.involutive.injective] at hc
  omega

/-- Delete whole matching pairs already dominated by a prescribed feasible set.
The resulting saving is paid by the actual order of the deleted set. -/
theorem pairing_forced_avoiding {G : SimpleGraph V} (M : PerfectPairing G) (k : ℕ)
    (S R : Finset V) (hdeg : DegenerateOn G k S)
    (honeS : ∀ v ∈ S, M.mate v ∉ S) (havoidS : Disjoint S R)
    (hclosed : ∀ v ∈ R, M.mate v ∈ R)
    (hdomR : ∀ v ∈ R, ∃ s ∈ S, G.Adj s v) :
    ∃ D : Finset V, S ⊆ D ∧ Dominates G D ∧ DegenerateOn G k D ∧
      Disjoint D R ∧ 2 * D.card + R.card ≤ Fintype.card V := by
  classical
  let opts := (univ : Finset V).powerset.filter fun D =>
    S ⊆ D ∧ DegenerateOn G k D ∧ (∀ v ∈ D, M.mate v ∉ D) ∧ Disjoint D R
  have hmem : S ∈ opts := mem_filter.mpr
    ⟨mem_powerset.mpr (subset_univ _), Subset.rfl, hdeg, honeS, havoidS⟩
  obtain ⟨D, hD, hmax⟩ := opts.exists_max_image Finset.card ⟨S, hmem⟩
  obtain ⟨hSD, hd, hone, havoid⟩ := (mem_filter.mp hD).2
  refine ⟨D, hSD, ?_, hd, havoid, pairing_partial_card_avoiding M D R hone havoid hclosed⟩
  intro v hvD
  by_cases hvR : v ∈ R
  · obtain ⟨s, hs, hsv⟩ := hdomR v hvR
    exact ⟨s, hSD hs, hsv⟩
  · by_contra hn
    push Not at hn
    have hmate : M.mate v ∉ D := by
      intro hm
      exact hn (M.mate v) hm (M.adjacent v).symm
    have hnew : insert v D ∈ opts := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (subset_univ _), hSD.trans (subset_insert _ _),
        degenerate_insert_nonneighbor hd v hn, ?_, ?_⟩
      · intro w hw hmw
        rcases mem_insert.mp hw with hwv | hw
        · subst w
          rcases mem_insert.mp hmw with he | hm
          · exact pairing_no_fixed M v he
          · exact hmate hm
        · rcases mem_insert.mp hmw with he | hm
          · have hh := congrArg M.mate he
            rw [M.involutive w] at hh
            exact hmate (hh ▸ hw)
          · exact hone w hw hm
      · exact disjoint_insert_left.mpr ⟨hvR, havoid⟩
    have hc := hmax (insert v D) hnew
    rw [card_insert_of_notMem hvD] at hc
    omega

theorem pairing_forced_avoiding_deficit {G : SimpleGraph V} (M : PerfectPairing G) (k : ℕ)
    (S R : Finset V) (hdeg : DegenerateOn G k S)
    (hone : ∀ v ∈ S, M.mate v ∉ S) (havoid : Disjoint S R)
    (hclosed : ∀ v ∈ R, M.mate v ∈ R)
    (hdom : ∀ v ∈ R, ∃ s ∈ S, G.Adj s v) :
    (R.card : ℝ) / 2 ≤ halfDeficit G k := by
  obtain ⟨D, _, hDdom, hDdeg, _, hc⟩ := pairing_forced_avoiding M k S R hdeg hone havoid hclosed hdom
  have hg : gammaK G k ≤ D.card :=
    gamma_le G (DegenerateOn G k) (exists_degenerate_dominating G k) hDdom hDdeg
  have hcR : 2 * (D.card : ℝ) + R.card ≤ Fintype.card V := by exact_mod_cast hc
  have hgR : (gammaK G k : ℝ) ≤ D.card := by exact_mod_cast hg
  unfold halfDeficit
  linarith

end DirectionA
