import DominationTransfer.Extremal

namespace DominationTransfer
open Finset ForestBipartite

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem exists_greedy_coloring (G : SimpleGraph V) (k : ℕ) (D : Finset V)
    (hD : DegenerateOn G k D) :
    ∃ colour : V → Fin (k + 1), ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → colour x ≠ colour y := by
  classical
  revert hD
  refine Finset.strongInductionOn D ?_
  intro D ih hD
  by_cases hne : D.Nonempty
  · obtain ⟨v, hv, hvdeg⟩ := hD D (subset_refl _) hne
    obtain ⟨colour, hcolour⟩ := ih (D.erase v) (erase_ssubset hv)
      (degenerate_mono hD (erase_subset _ _))
    let used := (neighbors G D v).image colour
    have hused : used.card ≤ k := (card_image_le).trans hvdeg
    have hfree : ∃ c : Fin (k + 1), c ∉ used := by
      by_contra hn
      push Not at hn
      have hh : (univ : Finset (Fin (k + 1))) ⊆ used := by
        intro c hc
        exact hn c
      have hc := card_le_card hh
      simp only [card_univ, Fintype.card_fin] at hc
      omega
    obtain ⟨c, hc⟩ := hfree
    refine ⟨fun x => if x = v then c else colour x, ?_⟩
    intro x hx y hy hxy
    by_cases hxv : x = v <;> by_cases hyv : y = v
    · exact (hxy.ne (hxv.trans hyv.symm)).elim
    · subst x
      simp only [if_pos rfl, if_neg hyv]
      intro he
      apply hc
      exact mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, hxy⟩, he.symm⟩
    · subst y
      simp only [if_neg hxv, if_pos rfl]
      intro he
      apply hc
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hxy.symm⟩, he⟩
    · simp only [if_neg hxv, if_neg hyv]
      exact hcolour x (mem_erase.mpr ⟨hxv, hx⟩) y (mem_erase.mpr ⟨hyv, hy⟩) hxy
  · exact ⟨fun _ => 0, by simp [not_nonempty_iff_eq_empty.mp hne]⟩

def ColorableOn (G : SimpleGraph V) (k : ℕ) (D : Finset V) : Prop :=
  (G.induce (D : Set V)).Colorable (k + 1)

theorem degenerate_colorable {G : SimpleGraph V} {k : ℕ} {D : Finset V}
    (hD : DegenerateOn G k D) : ColorableOn G k D := by
  obtain ⟨colour, hc⟩ := exists_greedy_coloring G k D hD
  refine ⟨SimpleGraph.Coloring.mk (fun v => colour v.val) ?_⟩
  intro v w hadj
  exact hc v.val v.property w.val w.property hadj

theorem colorable_cliqueBound {G : SimpleGraph V} {k : ℕ} {D : Finset V}
    (hD : ColorableOn G k D) : CliqueBound G k D := by
  classical
  obtain ⟨colour⟩ := hD
  intro T hTD hcl
  let f : T → Fin (k + 1) := fun v => colour ⟨v.val, hTD v.property⟩
  have hinj : Function.Injective f := by
    intro x y he
    by_contra hn
    have hne : x.val ≠ y.val := fun hh => hn (Subtype.ext hh)
    exact colour.valid (v := ⟨x.val, hTD x.property⟩) (w := ⟨y.val, hTD y.property⟩)
      (hcl x.val x.property y.val y.property hne) he
  have hh := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_coe, Fintype.card_fin] using hh

def colorableFamily (k : ℕ) : PropertyFamily := fun K => ColorableOn K.graph k
def cliqueFreeFamily (k : ℕ) : PropertyFamily := fun K => CliqueBound K.graph k

theorem colorable_contains (k : ℕ) : ContainsDegenerate k (colorableFamily k) :=
  fun _ _ h => degenerate_colorable h

theorem cliqueFree_contains (k : ℕ) : ContainsDegenerate k (cliqueFreeFamily k) :=
  fun _ _ h => degenerate_cliqueBound h

/-- Paper Corollary 6.2: actual (k+1)-colourable and K_(k+2)-free
domination constants equal the same full-parameter extremal value. -/
theorem shared_constants (Δ k : ℕ) (hΔ : 1 ≤ Δ) :
    cDegenerate Δ k = constant Δ k ∧
      cProperty Δ k (colorableFamily k) (colorable_contains k) = constant Δ k ∧
      cProperty Δ k (cliqueFreeFamily k) (cliqueFree_contains k) = constant Δ k :=
  ⟨main_exact_constant Δ k hΔ,
    property_squeeze Δ k hΔ _ _ (fun _ _ h => colorable_cliqueBound h),
    property_squeeze Δ k hΔ _ _ (fun _ _ h => h)⟩

end DominationTransfer
