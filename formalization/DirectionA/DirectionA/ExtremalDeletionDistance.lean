import DirectionA.DegenerateDisjointSum
import DirectionA.PathThreeRepair
import DirectionA.GraphDeletionTransfer

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem deficit_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (Δ k : ℕ) :
    deficit G Δ k = deficit H Δ k := by
  rw [deficit,deficit,gammaK_iso e,Fintype.card_congr e.toEquiv]

theorem deficit_disjoint_sum (G : SimpleGraph V) (H : SimpleGraph W) (Δ k : ℕ) :
    deficit (G ⊕g H) Δ k = deficit G Δ k + deficit H Δ k := by
  rw [deficit,deficit,deficit,gammaK_disjoint_sum,Fintype.card_sum]
  push_cast
  ring

theorem noIsolates_iso_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    NoIsolates G ↔ NoIsolates H := by
  constructor
  · intro h v
    obtain ⟨w,hw⟩ := h (e.symm v)
    exact ⟨e w,by simpa only [e.apply_symm_apply] using e.map_rel_iff.mpr hw⟩
  · intro h v
    obtain ⟨w,hw⟩ := h (e v)
    exact ⟨e.symm w,by simpa only [e.symm_apply_apply] using e.symm.map_rel_iff.mpr hw⟩

theorem noIsolates_disjoint_sum_iff (G : SimpleGraph V) (H : SimpleGraph W) :
    NoIsolates (G ⊕g H) ↔ NoIsolates G ∧ NoIsolates H := by
  constructor
  · intro h
    constructor
    · intro v
      obtain ⟨(w | w),hw⟩ := h (Sum.inl v)
      · exact ⟨w,hw⟩
      · cases hw
    · intro v
      obtain ⟨(w | w),hw⟩ := h (Sum.inr v)
      · cases hw
      · exact ⟨w,hw⟩
  · rintro ⟨hG,hH⟩
    exact noIsolates_disjoint_sum G H hG hH

/-- The full actual extremal equality class, including the empty graph. -/
def ExtremalAfterDeletion (G : SimpleGraph V) (X : Finset V) (Δ k : ℕ) : Prop :=
  NoIsolates (G.induce {v | v ∉ X}) ∧ deficit (G.induce {v | v ∉ X}) Δ k = 0

theorem exists_extremal_deletion_card (G : SimpleGraph V) (Δ k : ℕ) :
    ∃ n : ℕ, ∃ X : Finset V, ExtremalAfterDeletion G X Δ k ∧ X.card=n := by
  letI : IsEmpty {v : V // v ∉ (univ : Finset V)} := ⟨fun v => v.property (mem_univ _)⟩
  have hg : gammaK (G.induce {v | v ∉ (univ : Finset V)}) k = 0 := by
    have hu := gamma_le (G.induce {v | v ∉ (univ : Finset V)})
      (DegenerateOn _ k) (exists_degenerate_dominating _ k)
      (show Dominates _ ∅ from by intro v; exact (v.property (mem_univ _)).elim) (degenerate_empty _ k)
    change gammaK _ k ≤ (∅ : Finset {v : V // v ∉ (univ : Finset V)}).card at hu
    simpa using hu
  refine ⟨Fintype.card V,univ,⟨?_,?_⟩,card_univ⟩
  · intro v; exact (v.property (mem_univ _)).elim
  · simp [deficit,hg]

noncomputable def extremalDeletionDistance (G : SimpleGraph V) (Δ k : ℕ) : ℕ :=
  Nat.find (exists_extremal_deletion_card G Δ k)

theorem extremalDeletionDistance_spec (G : SimpleGraph V) (Δ k : ℕ) :
    ∃ X : Finset V, ExtremalAfterDeletion G X Δ k ∧ X.card=extremalDeletionDistance G Δ k :=
  Nat.find_spec (exists_extremal_deletion_card G Δ k)

theorem extremalDeletionDistance_le (G : SimpleGraph V) (X : Finset V) (Δ k : ℕ)
    (h : ExtremalAfterDeletion G X Δ k) : extremalDeletionDistance G Δ k ≤ X.card :=
  Nat.find_min' (exists_extremal_deletion_card G Δ k) ⟨X,h,rfl⟩

def emptyDeletionIso (G : SimpleGraph V) : G.induce {v | v ∉ (∅ : Finset V)} ≃g G where
  toFun := Subtype.val
  invFun v := ⟨v,by simp⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem extremalDeletionDistance_zero (G : SimpleGraph V) (Δ k : ℕ)
    (hn : NoIsolates G) (he : deficit G Δ k = 0) : extremalDeletionDistance G Δ k = 0 := by
  have ht : ExtremalAfterDeletion G ∅ Δ k :=
    ⟨(noIsolates_iso_iff (emptyDeletionIso G)).mpr hn,by rwa [deficit_iso (emptyDeletionIso G)]⟩
  simpa using extremalDeletionDistance_le G ∅ Δ k ht

theorem extremalAfterDeletion_disjoint_sum_iff (G : SimpleGraph V) (H : SimpleGraph W)
    (Δ k : ℕ) (hG : MaxDegreeLE G Δ) (hH : MaxDegreeLE H Δ) (X : Finset (V ⊕ W)) :
    ExtremalAfterDeletion (G ⊕g H) X Δ k ↔
      ExtremalAfterDeletion G X.toLeft Δ k ∧ ExtremalAfterDeletion H X.toRight Δ k := by
  let A := G.induce {v | v ∉ X.toLeft}
  let B := H.induce {v | v ∉ X.toRight}
  have hn := noIsolates_iso_iff (disjointSumDeletionIso G H X)
  have hd := deficit_iso (disjointSumDeletionIso G H X) Δ k
  rw [deficit_disjoint_sum] at hd
  constructor
  · rintro ⟨hno,he⟩
    obtain ⟨ha,hb⟩ := (noIsolates_disjoint_sum_iff A B).mp (hn.mpr hno)
    have hna := deficit_nonneg Δ k ha (maxDegree_induce _ Δ hG)
    have hnb := deficit_nonneg Δ k hb (maxDegree_induce _ Δ hH)
    exact ⟨⟨ha,by linarith⟩,⟨hb,by linarith⟩⟩
  · rintro ⟨⟨ha,hea⟩,⟨hb,heb⟩⟩
    exact ⟨hn.mp (noIsolates_disjoint_sum A B ha hb),by linarith⟩

/-- Exact distance additivity for the full actual equality class. -/
theorem extremalDeletionDistance_disjoint_sum (G : SimpleGraph V) (H : SimpleGraph W)
    (Δ k : ℕ) (hG : MaxDegreeLE G Δ) (hH : MaxDegreeLE H Δ) :
    extremalDeletionDistance (G ⊕g H) Δ k =
      extremalDeletionDistance G Δ k + extremalDeletionDistance H Δ k := by
  apply le_antisymm
  · obtain ⟨A,hA,hcA⟩ := extremalDeletionDistance_spec G Δ k
    obtain ⟨B,hB,hcB⟩ := extremalDeletionDistance_spec H Δ k
    have ht := (extremalAfterDeletion_disjoint_sum_iff G H Δ k hG hH (A.disjSum B)).mpr
      (by simpa using And.intro hA hB)
    have hu := extremalDeletionDistance_le _ _ Δ k ht
    rwa [card_disjSum,hcA,hcB] at hu
  · obtain ⟨X,hX,hc⟩ := extremalDeletionDistance_spec (G ⊕g H) Δ k
    obtain ⟨hL,hR⟩ := (extremalAfterDeletion_disjoint_sum_iff G H Δ k hG hH X).mp hX
    have hl := extremalDeletionDistance_le G X.toLeft Δ k hL
    have hr := extremalDeletionDistance_le H X.toRight Δ k hR
    have hs := card_toLeft_add_card_toRight (u := X)
    omega

theorem matchingPadding_extremal_deletion_all (t Δ k : ℕ) (hlarge : 2*k+4≤Δ)
    (X : Finset (Fin t × Bool)) (h : ExtremalAfterDeletion (matchingPadding t) X Δ k) : X=univ := by
  let R := (matchingPadding t).induce {v | v ∉ X}
  have hm : MaxDegreeLE R 1 := maxDegree_induce _ 1 (matchingPadding_maxDegree t)
  have hb := deficit_nonneg 1 k h.1 hm
  have hhalf : constant 1 k = (1:ℝ)/2 := (half_threshold 1 k).mpr (by omega)
  have he := h.2
  have hp := constant_gt_half Δ k hlarge
  unfold deficit at hb he
  rw [hhalf] at hb
  change 0≤(1:ℝ)/2*(Fintype.card {v : Fin t × Bool // v ∉ X}:ℝ)-(gammaK R k:ℝ) at hb
  change constant Δ k*(Fintype.card {v : Fin t × Bool // v ∉ X}:ℝ)-(gammaK R k:ℝ)=0 at he
  have hn : (Fintype.card {v : Fin t × Bool // v ∉ X}:ℝ)=0 := by
    have hprod : (constant Δ k-1/2)*(Fintype.card {v : Fin t × Bool // v ∉ X}:ℝ)≤0 := by
      nlinarith
    have hnonpos : (Fintype.card {v : Fin t × Bool // v ∉ X}:ℝ)≤0 := by
      exact le_of_not_gt fun ht => (not_lt_of_ge hprod) (mul_pos (sub_pos.mpr hp) ht)
    exact le_antisymm hnonpos (Nat.cast_nonneg _)
  have hcard := deletion_complement_card X
  have hz : Fintype.card {v : Fin t × Bool // v ∉ X}=0 := by exact_mod_cast hn
  exact eq_univ_of_card X (by simpa [hz] using hcard)

theorem matchingPadding_extremal_distance (t Δ k : ℕ) (hlarge : 2*k+4≤Δ) :
    extremalDeletionDistance (matchingPadding t) Δ k = 2*t := by
  obtain ⟨X,hX,hc⟩ := extremalDeletionDistance_spec (matchingPadding t) Δ k
  have he := matchingPadding_extremal_deletion_all t Δ k hlarge X hX
  simpa [he,Nat.mul_comm] using hc.symm

end DirectionA
