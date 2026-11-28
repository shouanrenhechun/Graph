import DominationTransfer.Coloring
import DominationTransfer.Optimization
import ForestBipartite.Main

namespace DominationTransfer
open Finset ForestBipartite

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite-set clique bound is equivalent to mathlib's actual
CliqueFree predicate on the selected induced graph. -/
theorem cliqueBound_iff_cliqueFree (G : SimpleGraph V) (k : ℕ) (D : Finset V) :
    CliqueBound G k D ↔ (G.induce (D : Set V)).CliqueFree (k + 2) := by
  classical
  constructor
  · intro hb T hT
    let S := T.image (fun v => v.val)
    have hSD : S ⊆ D := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
      exact x.property
    have hcl : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → G.Adj x y := by
      intro x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
      exact hT.isClique hu hv (fun he => hxy (congrArg Subtype.val he))
    have hc : S.card = T.card := card_image_of_injective _ Subtype.val_injective
    have hh := hb S hSD hcl
    rw [hc, hT.card_eq] at hh
    omega
  · intro hfree T hTD hcl
    by_contra hn
    let f : T → D := fun v => ⟨v.val, hTD v.property⟩
    let S := T.attach.image f
    have hf : Function.Injective f := by
      intro x y he
      exact Subtype.ext (congrArg (fun z : D => z.val) he)
    have hc : S.card = T.card := by simp only [S, card_image_of_injective _ hf, card_attach]
    have hS : (G.induce (D : Set V)).IsClique (S : Set D) := by
      intro x hx y hy hxy
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
      exact hcl u.val u.property v.val v.property (fun he => hxy (Subtype.ext he))
    have hf' : (G.induce (D : Set V)).CliqueFree T.card :=
      SimpleGraph.CliqueFree.mono (by omega : k + 2 ≤ T.card) hfree
    exact hf' S ⟨hS, hc⟩

def mathlibCliqueFreeFamily (k : ℕ) : PropertyFamily :=
  fun K D => (K.graph.induce (D : Set K.Vertex)).CliqueFree (k + 2)

theorem mathlibCliqueFree_contains (k : ℕ) : ContainsDegenerate k (mathlibCliqueFreeFamily k) :=
  fun K D h => (cliqueBound_iff_cliqueFree K.graph k D).mp (degenerate_cliqueBound h)

theorem shared_mathlib_constants (Δ k : ℕ) (hΔ : 1 ≤ Δ) :
    cDegenerate Δ k = constant Δ k ∧
      cProperty Δ k (colorableFamily k) (colorable_contains k) = constant Δ k ∧
      cProperty Δ k (mathlibCliqueFreeFamily k) (mathlibCliqueFree_contains k) = constant Δ k :=
  ⟨main_exact_constant Δ k hΔ,
    property_squeeze Δ k hΔ _ _ (fun _ _ h => colorable_cliqueBound h),
    property_squeeze Δ k hΔ _ _ (fun K D h => (cliqueBound_iff_cliqueFree K.graph k D).mpr h)⟩

noncomputable def restrictedRatios (Δ k : ℕ) (P : PropertyFamily) (hL : ContainsDegenerate k P)
    (R : FiniteGraph → Prop) : Set ℝ :=
  {x | ∃ K : FiniteGraph, Admissible Δ K ∧ R K ∧
    x = (gammaP k P hL K : ℝ) / Fintype.card K.Vertex}

theorem restricted_constants (Δ k : ℕ) (hΔ : 1 ≤ Δ)
    (P : PropertyFamily) (hL : ContainsDegenerate k P) (hU : ForbidsClique k P)
    (R : FiniteGraph → Prop)
    (hR : ∀ K : FiniteGraph, K.graph.Connected →
      (∃ v, degreeIn K.graph univ v = Δ) → R K) :
    sSup (restrictedRatios Δ k P hL R) = constant Δ k := by
  obtain ⟨K, hK, hratio, hconn, hdeg⟩ := exists_sharp_graph Δ k hΔ P hL hU
  apply supremum_eq_of_sharp
  · rintro x ⟨L, hLadm, hRL, rfl⟩
    exact ratio_upper Δ k P hL L hLadm
  · exact ⟨K, hK, hR K hconn hdeg, hratio.symm⟩

theorem connected_constants (Δ k : ℕ) (hΔ : 1 ≤ Δ)
    (P : PropertyFamily) (hL : ContainsDegenerate k P) (hU : ForbidsClique k P) :
    sSup (restrictedRatios Δ k P hL (fun K => K.graph.Connected)) = constant Δ k :=
  restricted_constants Δ k hΔ P hL hU _ (fun _ hc _ => hc)

theorem exact_degree_constants (Δ k : ℕ) (hΔ : 1 ≤ Δ)
    (P : PropertyFamily) (hL : ContainsDegenerate k P) (hU : ForbidsClique k P) :
    sSup (restrictedRatios Δ k P hL
      (fun K => ∃ v, degreeIn K.graph univ v = Δ)) = constant Δ k :=
  restricted_constants Δ k hΔ P hL hU _ (fun _ _ hd => hd)

theorem candidate_forest_specialization (Δ a : ℕ) :
    candidate Δ 1 a = ForestBipartite.candidate Δ a := by
  norm_num [candidate, ForestBipartite.candidate]

theorem constant_forest_specialization (Δ : ℕ) : constant Δ 1 = ForestBipartite.constant Δ := by
  classical
  have hf : candidate Δ 1 = ForestBipartite.candidate Δ :=
    funext fun a => candidate_forest_specialization Δ a
  have hc : candidates Δ 1 = ForestBipartite.candidates Δ := by
    simp only [candidates, ForestBipartite.candidates, Nat.sub_sub,
      hf, Nat.reduceAdd]
  simp only [constant, ForestBipartite.constant, hc]

/-- The new general-k constants specialize to the previously compiled forest
paper's actual supremum constants. -/
theorem forest_consistency (Δ : ℕ) (hΔ : 4 ≤ Δ) :
    cDegenerate Δ 1 = cForest Δ ∧ cDegenerate Δ 1 = cBip Δ := by
  rw [main_exact_constant Δ 1 (by omega), constant_forest_specialization]
  have hh := ForestBipartite.main_exact_constant Δ hΔ
  exact ⟨hh.1.symm, hh.2.symm⟩

theorem exact_half_threshold (Δ k : ℕ) (hΔ : 1 ≤ Δ) :
    cDegenerate Δ k = (1 : ℝ) / 2 ↔ Δ ≤ 2 * k + 3 := by
  rw [main_exact_constant Δ k hΔ]
  exact half_threshold Δ k

end DominationTransfer
