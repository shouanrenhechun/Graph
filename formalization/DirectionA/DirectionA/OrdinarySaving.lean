import DirectionA.PairingSaving

namespace DirectionA
open Finset ForestBipartite DominationTransfer
variable {V : Type*} [Fintype V] [DecidableEq V]

def OrdinarySaving {G : SimpleGraph V} (M : PerfectPairing G) (u : V) : Prop :=
  ∃ x y : V, x ≠ u ∧ x ≠ M.mate u ∧ y ≠ u ∧ y ≠ M.mate u ∧
    G.Adj u x ∧ G.Adj (M.mate u) y ∧ M.mate x ≠ y

theorem degenerate_of_card_le_succ (G : SimpleGraph V) (k : ℕ) (D : Finset V)
    (hc : D.card ≤ k + 1) : DegenerateOn G k D := by
  classical
  intro T hTD hT
  obtain ⟨v, hv⟩ := hT
  refine ⟨v, hv, ?_⟩
  have hsub : neighbors G T v ⊆ T.erase v := by
    intro w hw
    obtain ⟨hwT, hvw⟩ := mem_filter.mp hw
    exact mem_erase.mpr ⟨hvw.ne.symm, hwT⟩
  have hle := card_le_card hsub
  have hTDc := card_le_card hTD
  rw [card_erase_of_mem hv] at hle
  change (neighbors G T v).card ≤ k
  omega

theorem ordinarySaving_dominating {G : SimpleGraph V} (M : PerfectPairing G)
    {u : V} (hsave : OrdinarySaving M u) (k : ℕ) (hk : 1 ≤ k) :
    ∃ D : Finset V, Dominates G D ∧ DegenerateOn G k D ∧
      2 * D.card + 2 ≤ Fintype.card V := by
  classical
  obtain ⟨x, y, hxu, hxv, hyu, hyv, hux, hvy, hxy⟩ := hsave
  let S : Finset V := {x, y}
  let R : Finset V := {u, M.mate u}
  have hdeg : DegenerateOn G k S := by
    apply degenerate_of_card_le_succ
    have hc : S.card ≤ 2 := (card_insert_le _ _).trans (by simp)
    omega
  have hone : ∀ s ∈ S, M.mate s ∉ S := by
    intro s hs
    simp only [S, mem_insert, mem_singleton, not_or] at hs ⊢
    rcases hs with hs | hs <;> subst s
    · exact ⟨pairing_no_fixed M x, hxy⟩
    · refine ⟨?_, pairing_no_fixed M y⟩
      intro he
      have hh := congrArg M.mate he
      rw [M.involutive y] at hh
      exact hxy hh.symm
  have havoid : Disjoint S R := by
    apply disjoint_left.mpr
    intro s hs hr
    simp only [S, mem_insert, mem_singleton] at hs
    simp only [R, mem_insert, mem_singleton] at hr
    rcases hs with rfl | rfl
    · exact hr.elim hxu hxv
    · exact hr.elim hyu hyv
  have hclosed : ∀ v ∈ R, M.mate v ∈ R := by
    intro v hv
    simp only [R, mem_insert, mem_singleton] at hv ⊢
    rcases hv with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl (M.involutive u)
  have hdom : ∀ v ∈ R, ∃ s ∈ S, G.Adj s v := by
    intro v hv
    simp only [R, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨x, by simp [S], hux.symm⟩
    · exact ⟨y, by simp [S], hvy.symm⟩
  obtain ⟨D, _, hD, hd, _, hc⟩ := pairing_forced_avoiding M k S R hdeg hone havoid hclosed hdom
  have hR : R.card = 2 := by simp [R, (pairing_no_fixed M u).symm]
  exact ⟨D, hD, hd, hR ▸ hc⟩

theorem ordinarySaving_deficit {G : SimpleGraph V} (M : PerfectPairing G)
    {u : V} (hsave : OrdinarySaving M u) (k : ℕ) (hk : 1 ≤ k) :
    1 ≤ halfDeficit G k := by
  obtain ⟨D, hdom, hdeg, hc⟩ := ordinarySaving_dominating M hsave k hk
  have hg : gammaK G k ≤ D.card :=
    gamma_le G (DegenerateOn G k) (exists_degenerate_dominating G k) hdom hdeg
  have hcR : 2 * (D.card : ℝ) + 2 ≤ Fintype.card V := by exact_mod_cast hc
  have hgR : (gammaK G k : ℝ) ≤ D.card := by exact_mod_cast hg
  unfold halfDeficit
  linarith

theorem ordinary_half_no_saving {G : SimpleGraph V} (M : PerfectPairing G)
    (hhalf : ∀ D : Finset V, Dominates G D → Fintype.card V ≤ 2 * D.card) :
    ∀ u, ¬ OrdinarySaving M u := by
  intro u hs
  obtain ⟨D, hdom, _, hc⟩ := ordinarySaving_dominating M hs 1 (by omega)
  have hh := hhalf D hdom
  omega

theorem nonsaving_cross_mates {G : SimpleGraph V} (M : PerfectPairing G) {u x y : V}
    (hn : ¬ OrdinarySaving M u) (hxu : x ≠ u) (hxv : x ≠ M.mate u)
    (hyu : y ≠ u) (hyv : y ≠ M.mate u) (hux : G.Adj u x)
    (hvy : G.Adj (M.mate u) y) : M.mate x = y := by
  by_contra hxy
  exact hn ⟨x, y, hxu, hxv, hyu, hyv, hux, hvy, hxy⟩

end DirectionA
