import DirectionA.SixVertexModels

namespace DirectionA
open Finset ForestBipartite DominationTransfer

def sixOptimalSets (t : Fin 4) : Finset (Finset SixVertex) :=
  (univ : Finset SixVertex).powerset.filter fun D => D.card = 3 ∧ SixIndependentDom (sixCanonicalMatrix t) D

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem six_exception_optimum_counts :
    (sixOptimalSets 0).card = 2 ∧ (sixOptimalSets 1).card = 4 ∧
      (sixOptimalSets 2).card = 3 ∧ (sixOptimalSets 3).card = 2 := by
  decide

theorem mem_sixOptimalSets_iff (t : Fin 4) (D : Finset SixVertex) :
    D ∈ sixOptimalSets t ↔ Dominates (sixException t) D ∧
      DegenerateOn (sixException t) 0 D ∧ D.card = gammaK (sixException t) 0 := by
  classical
  constructor
  · intro h
    obtain ⟨hc,hd,hi⟩ := (mem_filter.mp h).2
    exact ⟨hd,(degenerate_zero_iff_independent _ D).mpr hi,by rwa [six_exception_gamma]⟩
  · rintro ⟨hd,hdeg,hc⟩
    rw [six_exception_gamma] at hc
    exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),hc,hd,
      (degenerate_zero_iff_independent _ D).mp hdeg⟩

end DirectionA
