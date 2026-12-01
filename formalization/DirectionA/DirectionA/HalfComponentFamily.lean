import DirectionA.HalfModelDegrees
import DirectionA.ComponentDomination

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- A structural graph family only. No domination number or required bound
is included in the certificate. Finite base graphs use Fin m to avoid universes. -/
def HalfComponentModel (F : SimpleGraph V) (Δ : ℕ) : Prop :=
  (2 ≤ Δ ∧ Nonempty (squareGraph ≃g F)) ∨
  ∃ m : ℕ, ∃ H : SimpleGraph (Fin m), MaxDegreeLE H (Δ - 1) ∧
    Nonempty (leafCorona H ≃g F)

theorem halfComponentModel_iso {F : SimpleGraph V} {J : SimpleGraph W}
    (e : F ≃g J) (Δ : ℕ) (h : HalfComponentModel F Δ) : HalfComponentModel J Δ := by
  rcases h with ⟨hd,⟨f⟩⟩ | ⟨m,H,hd,⟨f⟩⟩
  · exact Or.inl ⟨hd,⟨f.trans e⟩⟩
  · exact Or.inr ⟨m,H,hd,⟨f.trans e⟩⟩

theorem halfComponentModel_of_leaf_iso {H : SimpleGraph V} {F : SimpleGraph W}
    (e : leafCorona H ≃g F) (Δ : ℕ) (hΔ : 1 ≤ Δ) (hF : MaxDegreeLE F Δ) :
    HalfComponentModel F Δ := by
  classical
  let r : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let J := H.comap r
  let f : J ≃g H := SimpleGraph.Iso.comap r H
  have hH := leafCorona_iso_base_degree e Δ hΔ hF
  exact Or.inr ⟨Fintype.card V,J,maxDegree_iso f (Δ-1) hH,⟨(leafCorona_iso f).trans e⟩⟩

theorem halfComponentModel_card {F : SimpleGraph V} (Δ k : ℕ)
    (h : HalfComponentModel F Δ) : Fintype.card V = 2 * gammaK F k := by
  classical
  rcases h with ⟨_,⟨e⟩⟩ | ⟨m,H,_,⟨e⟩⟩
  · have hg := gammaK_iso e k
    rw [square_gamma] at hg
    have hc := Fintype.card_congr e.toEquiv
    have hn : Fintype.card V = 4 := by simpa using hc.symm
    omega
  · have hg := gammaK_iso e k
    rw [leafCorona_gamma] at hg
    have hc := Fintype.card_congr e.toEquiv
    have hn : Fintype.card V = m * 2 := by simpa using hc.symm
    have hm : gammaK F k = m := by simpa using hg.symm
    omega

def component_root_iso {G : SimpleGraph V} (c : G.ConnectedComponent) (u : V)
    (hu : u ∈ c.supp) : G.induce {z | G.Reachable u z} ≃g c.toSimpleGraph where
  toFun z := ⟨z.val, (SimpleGraph.ConnectedComponent.sound z.property).symm.trans hu⟩
  invFun z := ⟨z.val, SimpleGraph.ConnectedComponent.exact (hu.trans z.property.symm)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem halfComponentModel_global_lower (G : SimpleGraph V) (Δ k : ℕ)
    (h : ∀ u, HalfComponentModel (G.induce {z | G.Reachable u z}) Δ) :
    Fintype.card V ≤ 2 * gammaK G k := by
  classical
  apply componentwise_half_lower G k
  intro c
  letI : Fintype c := Fintype.ofFinite _
  obtain ⟨u,hu⟩ := c.nonempty_supp
  have hh := halfComponentModel_iso (component_root_iso c u hu) Δ (h u)
  exact (halfComponentModel_card Δ k hh).le

end DirectionA
