import DirectionA.HalfMatchingComponents
import DirectionA.SquareDomination

namespace DirectionA
open Finset ForestBipartite DominationTransfer
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem dominates_iso_image {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {D : Finset V} (hD : Dominates G D) : Dominates H (D.image e) := by
  classical
  intro w hw
  have hn : e.symm w ∉ D := by
    intro hm
    exact hw (mem_image.mpr ⟨e.symm w, hm, e.apply_symm_apply w⟩)
  obtain ⟨v,hv,hvw⟩ := hD (e.symm w) hn
  refine ⟨e v, mem_image.mpr ⟨v,hv,rfl⟩, ?_⟩
  simpa only [e.apply_symm_apply] using e.map_rel_iff.mpr hvw

theorem gammaK_iso_le {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    gammaK H k ≤ gammaK G k := by
  classical
  obtain ⟨D,hd,hdeg,hc⟩ := gamma_spec G (DegenerateOn G k) (exists_degenerate_dominating G k)
  have ht := degenerate_image G H e e.injective (fun _ _ => e.map_rel_iff) k D hdeg
  have hh := gamma_le H (DegenerateOn H k) (exists_degenerate_dominating H k)
    (dominates_iso_image e hd) ht
  rw [card_image_of_injective _ e.injective, hc] at hh
  exact hh

theorem gammaK_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    gammaK G k = gammaK H k :=
  le_antisymm (gammaK_iso_le e.symm k) (gammaK_iso_le e k)

theorem maxDegree_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (Δ : ℕ) (hH : MaxDegreeLE H Δ) : MaxDegreeLE G Δ := by
  classical
  intro v
  have hi : (univ : Finset V).image e = univ := by
    ext w
    simp only [mem_image, mem_univ, true_and, iff_true]
    exact e.surjective w
  have hd := degreeIn_image G H e e.injective (fun _ _ => e.map_rel_iff) univ v
  rw [hi] at hd
  rw [← hd]
  exact hH (e v)

theorem maxDegree_induce {G : SimpleGraph V} (S : Set V) [Fintype S] (Δ : ℕ)
    (hG : MaxDegreeLE G Δ) : MaxDegreeLE (G.induce S) Δ := by
  classical
  intro v
  have hd := degreeIn_image (G.induce S) G Subtype.val Subtype.val_injective
    (fun _ _ => Iff.rfl) univ v
  rw [← hd]
  have hs : neighbors G ((univ : Finset S).image Subtype.val) v.val ⊆ neighbors G univ v.val := by
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩
  exact (card_le_card hs).trans (hG v.val)

end DirectionA
