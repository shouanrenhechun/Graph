import DominationTransfer.Main

namespace DominationTransfer
open Finset ForestBipartite

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem degenerate_one_forest {G : SimpleGraph V} {D : Finset V}
    (hD : DegenerateOn G 1 D) : ForestOn G D := by
  classical
  obtain ⟨rank, hinj, hord⟩ := exists_order_of_degenerate G 1 D hD
  apply oneEarlier_forest hinj
  intro v hv x hx y hy hvx hvy hrx hry
  exact (card_le_one.mp (hord v hv))
    x (mem_filter.mpr ⟨mem_filter.mpr ⟨hx, hvx⟩, hrx⟩)
    y (mem_filter.mpr ⟨mem_filter.mpr ⟨hy, hvy⟩, hry⟩)

theorem forest_degenerate_one {G : SimpleGraph V} {D : Finset V}
    (hD : ForestOn G D) : DegenerateOn G 1 D := by
  classical
  intro S hSD hne
  let H := G.induce (S : Set V)
  let f : H →g G.induce (D : Set V) :=
    ⟨fun v => ⟨v.val, hSD v.property⟩, fun h => h⟩
  have hinj : Function.Injective f := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : D => z.val) he)
  have hacy : H.IsAcyclic := hD.comap f hinj
  letI : Nonempty S := by obtain ⟨v, hv⟩ := hne; exact ⟨⟨v, hv⟩⟩
  obtain ⟨u, v, p, hp, hmax⟩ := SimpleGraph.Walk.exists_isPath_forall_isPath_length_le_length H
  have hneighbor : ∀ w, H.Adj u w → w = p.snd := by
    intro w huw
    have hw : w ∈ p.support := by
      by_contra hn
      have hpath : (p.cons huw.symm).IsPath := hp.cons hn
      have hh := hmax w v (p.cons huw.symm) hpath
      simp only [SimpleGraph.Walk.length_cons] at hh
      omega
    exact hacy.eq_snd_of_adj_start hp huw hw
  refine ⟨u.val, u.property, ?_⟩
  apply card_le_one.mpr
  intro x hx y hy
  have hxu : H.Adj u ⟨x, (mem_filter.mp hx).1⟩ := (mem_filter.mp hx).2
  have hyu : H.Adj u ⟨y, (mem_filter.mp hy).1⟩ := (mem_filter.mp hy).2
  have hxe := hneighbor ⟨x, (mem_filter.mp hx).1⟩ hxu
  have hye := hneighbor ⟨y, (mem_filter.mp hy).1⟩ hyu
  exact congrArg (fun z : S => z.val) (hxe.trans hye.symm)

theorem degenerate_one_iff_forest (G : SimpleGraph V) (D : Finset V) :
    DegenerateOn G 1 D ↔ ForestOn G D :=
  ⟨degenerate_one_forest, forest_degenerate_one⟩

theorem gamma_forest_consistency (G : SimpleGraph V) :
    gamma G (DegenerateOn G 1) (exists_degenerate_dominating G 1) = gammaForest G := by
  obtain ⟨D, hD, hdeg, hcD⟩ := gamma_spec G (DegenerateOn G 1) (exists_degenerate_dominating G 1)
  have hF := gammaForest_le ⟨hD, degenerate_one_forest hdeg⟩
  obtain ⟨F, hFdom, hcF⟩ := gammaForest_spec G
  have hmin := gamma_le G (DegenerateOn G 1) (exists_degenerate_dominating G 1)
    hFdom.1 (forest_degenerate_one hFdom.2)
  omega

theorem degenerate_zero_iff_independent (G : SimpleGraph V) (D : Finset V) :
    DegenerateOn G 0 D ↔ ∀ x ∈ D, ∀ y ∈ D, ¬ G.Adj x y := by
  constructor
  · intro hD
    obtain ⟨colour⟩ := degenerate_colorable hD
    intro x hx y hy hxy
    have he : colour ⟨x, hx⟩ = colour ⟨y, hy⟩ := by
      apply Fin.ext
      have hhx := (colour ⟨x, hx⟩).isLt
      have hhy := (colour ⟨y, hy⟩).isLt
      omega
    exact colour.valid (v := ⟨x, hx⟩) (w := ⟨y, hy⟩) hxy he
  · intro hind
    have hh := degenerate_union_independent (degenerate_empty G 0) hind (by simp)
    simpa using hh

end DominationTransfer
