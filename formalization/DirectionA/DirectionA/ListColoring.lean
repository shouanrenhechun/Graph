import DominationTransfer.Coloring

namespace DirectionA
open Finset ForestBipartite DominationTransfer
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- List colouring on the selected induced graph. Colours outside D are
irrelevant; using inhabited colour types permits a total ambient function. -/
def ListColorableOn (G : SimpleGraph V) (k : ℕ) (D : Finset V) : Prop :=
  ∀ (α : Type) [Inhabited α] [DecidableEq α] (L : V → Finset α),
    (∀ v ∈ D, k + 1 ≤ (L v).card) →
    ∃ colour : V → α, (∀ v ∈ D, colour v ∈ L v) ∧
      ∀ x ∈ D, ∀ y ∈ D, G.Adj x y → colour x ≠ colour y

theorem degenerate_listColorable {G : SimpleGraph V} {k : ℕ} {D : Finset V}
    (hD : DegenerateOn G k D) : ListColorableOn G k D := by
  classical
  intro α _ _ L hL
  revert hD hL
  refine Finset.strongInductionOn D ?_
  intro D ih hD hL
  by_cases hne : D.Nonempty
  · obtain ⟨v, hv, hvdeg⟩ := hD D (subset_refl _) hne
    obtain ⟨colour, hmem, hcolour⟩ := ih (D.erase v) (erase_ssubset hv)
      (degenerate_mono hD (erase_subset _ _)) (fun x hx => hL x (mem_of_mem_erase hx))
    let used := (neighbors G D v).image colour
    have hused : used.card ≤ k := (card_image_le).trans hvdeg
    have hfree : ∃ c ∈ L v, c ∉ used := by
      by_contra hn
      push Not at hn
      have hsub : L v ⊆ used := by intro c hc; exact hn c hc
      have hc := card_le_card hsub
      have hh := hL v hv
      omega
    obtain ⟨c, hc, hcu⟩ := hfree
    refine ⟨fun x => if x = v then c else colour x, ?_, ?_⟩
    · intro x hx
      by_cases he : x = v
      · subst x; simpa using hc
      · simp only [ite_eq_right_iff, he, ↓reduceIte]
        exact hmem x (mem_erase.mpr ⟨he, hx⟩)
    · intro x hx y hy hxy
      by_cases hxv : x = v <;> by_cases hyv : y = v
      · exact (hxy.ne (hxv.trans hyv.symm)).elim
      · subst x
        simp only [ite_eq_left, ite_eq_right hyv]
        intro he
        apply hcu
        exact mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, hxy⟩, he.symm⟩
      · subst y
        simp only [ite_eq_right hxv, ite_eq_left]
        intro he
        apply hcu
        exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hx, hxy.symm⟩, he⟩
      · simp only [ite_eq_right hxv, ite_eq_right hyv]
        exact hcolour x (mem_erase.mpr ⟨hxv, hx⟩) y (mem_erase.mpr ⟨hyv, hy⟩) hxy
  · exact ⟨fun _ => default, by simp [not_nonempty_iff_eq_empty.mp hne],
      by simp [not_nonempty_iff_eq_empty.mp hne]⟩

theorem listColorable_colorable {G : SimpleGraph V} {k : ℕ} {D : Finset V}
    (hD : ListColorableOn G k D) : ColorableOn G k D := by
  classical
  obtain ⟨colour, _, hc⟩ := hD (Fin (k + 1)) (fun _ => univ) (by simp)
  refine ⟨SimpleGraph.Coloring.mk (fun v => colour v.val) ?_⟩
  intro v w hadj
  exact hc v.val v.property w.val w.property hadj

def listColorableFamily (k : ℕ) : PropertyFamily := fun K => ListColorableOn K.graph k

theorem listColorable_contains (k : ℕ) : ContainsDegenerate k (listColorableFamily k) :=
  fun _ _ h => degenerate_listColorable h

/-- Paper A5.2.1: the actual supremum of minimum list-colourable dominating
set ratios equals the all-parameter exact constant. -/
theorem list_coloring_exact_constant (Δ k : ℕ) (hΔ : 1 ≤ Δ) :
    cProperty Δ k (listColorableFamily k) (listColorable_contains k) = constant Δ k :=
  property_squeeze Δ k hΔ _ _ (fun _ _ h => colorable_cliqueBound (listColorable_colorable h))

end DirectionA
