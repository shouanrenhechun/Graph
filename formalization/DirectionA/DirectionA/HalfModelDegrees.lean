import DirectionA.DominationIso

namespace DirectionA
open Finset ForestBipartite DominationTransfer
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem leafCorona_core_degree (H : SimpleGraph V) (v : V) :
    degreeIn (leafCorona H) univ (v,false) = degreeIn H univ v + 1 := by
  classical
  have he : neighbors (leafCorona H) univ (v,false) =
      insert (v,true) ((neighbors H univ v).image fun w => (w,false)) := by
    ext ⟨w,b⟩
    simp only [neighbors, mem_filter, mem_univ, true_and, mem_insert, mem_image, Prod.mk.injEq]
    cases b <;> simp [leafCorona, leafAdj, eq_comm]
  unfold degreeIn
  rw [he, card_insert_of_notMem (by simp), card_image_of_injective _ (by
    intro x y he; exact congrArg Prod.fst he)]

theorem leafCorona_leaf_degree (H : SimpleGraph V) (v : V) :
    degreeIn (leafCorona H) univ (v,true) = 1 := by
  classical
  have he : neighbors (leafCorona H) univ (v,true) = {(v,false)} := by
    ext ⟨w,b⟩
    simp only [neighbors, mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
    cases b <;> simp [leafCorona, leafAdj, eq_comm]
  rw [degreeIn, he, card_singleton]

theorem leafCorona_maxDegree_iff (H : SimpleGraph V) (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    MaxDegreeLE (leafCorona H) Δ ↔ MaxDegreeLE H (Δ - 1) := by
  constructor
  · intro h v
    have hh := h (v,false)
    rw [leafCorona_core_degree] at hh
    omega
  · intro h ⟨v,b⟩
    cases b
    · rw [leafCorona_core_degree]
      have hh := h v
      omega
    · rw [leafCorona_leaf_degree]
      exact hΔ

theorem square_degree_exact (v : Bool × Bool) : degreeIn squareGraph univ v = 2 := by
  classical
  have hu : (univ : Finset (Bool × Bool)) =
      {(false,false),(false,true),(true,false),(true,true)} := by
    ext ⟨a,b⟩
    cases a <;> cases b <;> simp
  rcases v with ⟨a,b⟩
  cases a <;> cases b <;>
    norm_num [degreeIn, neighbors, hu, squareGraph, Finset.filter_insert, Finset.filter_singleton]

theorem square_iso_degree_bound {F : SimpleGraph W} (e : squareGraph ≃g F)
    (Δ : ℕ) (hF : MaxDegreeLE F Δ) : 2 ≤ Δ := by
  have hh := maxDegree_iso e Δ hF (false,false)
  rwa [square_degree_exact] at hh

theorem leafCorona_iso_base_degree {H : SimpleGraph V} {F : SimpleGraph W}
    (e : leafCorona H ≃g F) (Δ : ℕ) (hΔ : 1 ≤ Δ) (hF : MaxDegreeLE F Δ) :
    MaxDegreeLE H (Δ - 1) :=
  (leafCorona_maxDegree_iff H Δ hΔ).mp (maxDegree_iso e Δ hF)

def leafCorona_iso {H : SimpleGraph V} {J : SimpleGraph W} (e : H ≃g J) :
    leafCorona H ≃g leafCorona J where
  toEquiv := e.toEquiv.prodCongr (Equiv.refl Bool)
  map_rel_iff' := by
    rintro ⟨v,b⟩ ⟨w,c⟩
    cases b <;> cases c
    · exact e.map_rel_iff
    · exact e.injective.eq_iff
    · exact e.injective.eq_iff
    · rfl

end DirectionA
