import DirectionA.OrdinarySixSharpness
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Finset.Sum

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped BigOperators Classical
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem dominates_disjoint_sum {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Finset V} {E : Finset W} (hD : Dominates G D) (hE : Dominates H E) :
    Dominates (G ⊕g H) (D.disjSum E) := by
  rintro (v | w) hv
  · obtain ⟨u,hu,huv⟩ := hD v (by simpa using hv)
    exact ⟨Sum.inl u,by simpa using hu,huv⟩
  · obtain ⟨u,hu,huw⟩ := hE w (by simpa using hv)
    exact ⟨Sum.inr u,by simpa using hu,huw⟩

theorem dominates_disjoint_sum_left {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Finset (V ⊕ W)} (hD : Dominates (G ⊕g H) D) : Dominates G D.toLeft := by
  intro v hv
  obtain ⟨u,hu,huv⟩ := hD (Sum.inl v) (by simpa using hv)
  rcases u with u | u
  · exact ⟨u,by simpa using hu,huv⟩
  · cases huv

theorem dominates_disjoint_sum_right {G : SimpleGraph V} {H : SimpleGraph W}
    {D : Finset (V ⊕ W)} (hD : Dominates (G ⊕g H) D) : Dominates H D.toRight := by
  intro v hv
  obtain ⟨u,hu,huv⟩ := hD (Sum.inr v) (by simpa using hv)
  rcases u with u | u
  · cases huv
  · exact ⟨u,by simpa using hu,huv⟩

theorem gammaOrd_disjoint_sum (G : SimpleGraph V) (H : SimpleGraph W) :
    gammaOrd (G ⊕g H) = gammaOrd G + gammaOrd H := by
  apply le_antisymm
  · obtain ⟨D,hD,_,hc⟩ := gamma_spec G (fun _ => True) (exists_ordinary_dominating G)
    obtain ⟨E,hE,_,he⟩ := gamma_spec H (fun _ => True) (exists_ordinary_dominating H)
    have hu := gamma_le (G ⊕g H) (fun _ => True) (exists_ordinary_dominating _)
      (dominates_disjoint_sum hD hE) trivial
    change gammaOrd (G ⊕g H) ≤ (D.disjSum E).card at hu
    rw [card_disjSum] at hu
    change D.card=gammaOrd G at hc
    change E.card=gammaOrd H at he
    omega
  · obtain ⟨D,hD,_,hc⟩ := gamma_spec (G ⊕g H) (fun _ => True) (exists_ordinary_dominating _)
    have hl := gamma_le G (fun _ => True) (exists_ordinary_dominating G)
      (dominates_disjoint_sum_left hD) trivial
    have hr := gamma_le H (fun _ => True) (exists_ordinary_dominating H)
      (dominates_disjoint_sum_right hD) trivial
    have hs := card_toLeft_add_card_toRight (u := D)
    change gammaOrd G ≤ D.toLeft.card at hl
    change gammaOrd H ≤ D.toRight.card at hr
    change D.card=gammaOrd (G ⊕g H) at hc
    omega

theorem noIsolates_disjoint_sum (G : SimpleGraph V) (H : SimpleGraph W)
    (hG : NoIsolates G) (hH : NoIsolates H) : NoIsolates (G ⊕g H) := by
  rintro (v | w)
  · obtain ⟨u,hu⟩ := hG v
    exact ⟨Sum.inl u,hu⟩
  · obtain ⟨u,hu⟩ := hH w
    exact ⟨Sum.inr u,hu⟩

theorem maxDegree_disjoint_sum (G : SimpleGraph V) (H : SimpleGraph W) (Δ : ℕ)
    (hG : MaxDegreeLE G Δ) (hH : MaxDegreeLE H Δ) : MaxDegreeLE (G ⊕g H) Δ := by
  rintro (v | w)
  · have he : neighbors (G ⊕g H) univ (Sum.inl v) = (neighbors G univ v).image Sum.inl := by
      ext (x | y) <;> simp [neighbors]
    unfold degreeIn
    rw [he,card_image_of_injective _ Sum.inl_injective]
    exact hG v
  · have he : neighbors (G ⊕g H) univ (Sum.inr w) = (neighbors H univ w).image Sum.inr := by
      ext (x | y) <;> simp [neighbors]
    unfold degreeIn
    rw [he,card_image_of_injective _ Sum.inr_injective]
    exact hH w

theorem ordinary_half_of_iso {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hno : NoIsolates H)
    (hhalf : ∀ D : Finset W, Dominates H D → Fintype.card W ≤ 2*D.card) :
    NoIsolates G ∧ ∀ D : Finset V, Dominates G D → Fintype.card V ≤ 2*D.card := by
  constructor
  · intro v
    obtain ⟨w,hw⟩ := hno (e v)
    exact ⟨e.symm w,by simpa only [e.symm_apply_apply] using e.symm.map_rel_iff.mpr hw⟩
  · intro D hD
    have hh := hhalf (D.image e) (dominates_iso_image e hD)
    rw [card_image_of_injective _ e.injective] at hh
    rw [Fintype.card_congr e.toEquiv]
    exact hh

/-- A half-order no-isolates disjoint sum forces the same on each summand;
the other summand has ordinary domination at most half its order. -/
theorem ordinary_half_disjoint_sum_left (G : SimpleGraph V) (H : SimpleGraph W)
    (hno : NoIsolates (G ⊕g H))
    (hhalf : ∀ D : Finset (V ⊕ W), Dominates (G ⊕g H) D →
      Fintype.card (V ⊕ W) ≤ 2*D.card) :
    NoIsolates G ∧ ∀ D : Finset V, Dominates G D → Fintype.card V ≤ 2*D.card := by
  have hnG : NoIsolates G := by
    intro v
    obtain ⟨(u | w),h⟩ := hno (Sum.inl v)
    · exact ⟨u,h⟩
    · cases h
  have hnH : NoIsolates H := by
    intro w
    obtain ⟨(v | u),h⟩ := hno (Sum.inr w)
    · cases h
    · exact ⟨u,h⟩
  refine ⟨hnG,?_⟩
  intro D hD
  obtain ⟨E,hE,_,hc⟩ := gamma_spec H (fun _ => True) (exists_ordinary_dominating H)
  have hb := ordinaryDeficit_nonneg H hnH
  unfold ordinaryDeficit at hb
  have ht := hhalf (D.disjSum E) (dominates_disjoint_sum hD hE)
  simp only [Fintype.card_sum,card_disjSum] at ht
  have htR : (Fintype.card V:ℝ)+Fintype.card W ≤ 2*((D.card:ℝ)+E.card) := by exact_mod_cast ht
  have hcR : (E.card:ℝ)=gammaOrd H := by exact_mod_cast hc
  have hl : (Fintype.card V:ℝ) ≤ 2*D.card := by linarith
  exact_mod_cast hl

/-- Explicit actual isomorphism: deleting from a disjoint sum commutes
with deleting its two actual restrictions. -/
def disjointSumDeletionIso (G : SimpleGraph V) (H : SimpleGraph W) (X : Finset (V ⊕ W)) :
    (G.induce {v | v ∉ X.toLeft}) ⊕g (H.induce {w | w ∉ X.toRight}) ≃g
      (G ⊕g H).induce {z | z ∉ X} where
  toFun
    | .inl v => ⟨Sum.inl v.val,by simpa using v.property⟩
    | .inr w => ⟨Sum.inr w.val,by simpa using w.property⟩
  invFun
    | ⟨.inl v,hv⟩ => Sum.inl ⟨v,by simpa using hv⟩
    | ⟨.inr w,hw⟩ => Sum.inr ⟨w,by simpa using hw⟩
  left_inv := by rintro (⟨v,hv⟩ | ⟨w,hw⟩) <;> rfl
  right_inv := by rintro ⟨(v | w),h⟩ <;> rfl
  map_rel_iff' := by rintro (v | w) (v' | w') <;> rfl

theorem ordinaryHalfAfterDeletion_disjoint_sum_left (G : SimpleGraph V) (H : SimpleGraph W)
    (X : Finset (V ⊕ W)) (h : OrdinaryHalfAfterDeletion (G ⊕g H) X) :
    OrdinaryHalfAfterDeletion G X.toLeft := by
  obtain ⟨hn,hh⟩ := ordinary_half_of_iso (disjointSumDeletionIso G H X) h.1 h.2
  exact ordinary_half_disjoint_sum_left _ _ hn hh

end DirectionA
