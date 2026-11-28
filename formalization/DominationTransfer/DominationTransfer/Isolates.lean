import DominationTransfer.Main

namespace DominationTransfer
open Finset ForestBipartite

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

theorem degreeIn_image (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (hinj : Function.Injective f) (hadj : ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y)
    (D : Finset V) (v : V) : degreeIn H (D.image f) (f v) = degreeIn G D v := by
  classical
  have he : neighbors H (D.image f) (f v) = (neighbors G D v).image f := by
    ext w
    constructor
    · intro hw
      obtain ⟨u, hu, he⟩ := mem_image.mp (mem_filter.mp hw).1
      have hwu := (mem_filter.mp hw).2
      subst w
      exact mem_image.mpr ⟨u, mem_filter.mpr ⟨hu, (hadj v u).mp hwu⟩, rfl⟩
    · intro hw
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hw
      exact mem_filter.mpr ⟨mem_image.mpr ⟨u, (mem_filter.mp hu).1, rfl⟩,
        (hadj v u).mpr (mem_filter.mp hu).2⟩
  unfold degreeIn
  rw [he, card_image_of_injective _ hinj]

theorem degenerate_image (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W)
    (hinj : Function.Injective f) (hadj : ∀ x y, H.Adj (f x) (f y) ↔ G.Adj x y)
    (k : ℕ) (D : Finset V) (hD : DegenerateOn G k D) : DegenerateOn H k (D.image f) := by
  classical
  intro S hS hne
  let T := D.filter fun v => f v ∈ S
  have hTimage : T.image f = S := by
    ext w
    constructor
    · rintro hw
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hw
      exact (mem_filter.mp hv).2
    · intro hw
      obtain ⟨v, hv, rfl⟩ := mem_image.mp (hS hw)
      exact mem_image.mpr ⟨v, mem_filter.mpr ⟨hv, hw⟩, rfl⟩
  have hTne : T.Nonempty := by
    obtain ⟨w, hw⟩ := hne
    rw [← hTimage] at hw
    obtain ⟨v, hv, he⟩ := mem_image.mp hw
    exact ⟨v, hv⟩
  obtain ⟨v, hv, hdeg⟩ := hD T (filter_subset _ _) hTne
  refine ⟨f v, (mem_filter.mp hv).2, ?_⟩
  rw [← hTimage, degreeIn_image G H f hinj hadj]
  exact hdeg

noncomputable def isolates (G : SimpleGraph V) : Finset V := by
  classical exact univ.filter fun v => ¬ ∃ u, G.Adj v u

@[simp] theorem mem_isolates (G : SimpleGraph V) (v : V) :
    v ∈ isolates G ↔ ¬ ∃ u, G.Adj v u := by
  classical simp [isolates]

theorem isolated_in_every_dominating {G : SimpleGraph V} {D : Finset V}
    (hD : Dominates G D) : isolates G ⊆ D := by
  intro v hv
  by_contra hn
  obtain ⟨u, hu, huv⟩ := hD v hn
  exact (mem_isolates G v).mp hv ⟨u, huv.symm⟩

/-- Paper (28), as a constructed dominating set, including the edgeless case. -/
theorem isolated_upper_bound (G : SimpleGraph V) (Δ k : ℕ) (hΔ : MaxDegreeLE G Δ) :
    ∃ D : Finset V, Dominates G D ∧ DegenerateOn G k D ∧
      (D.card : ℝ) ≤ (isolates G).card +
        constant Δ k * (Fintype.card V - ((isolates G).card : ℝ)) := by
  classical
  let I := isolates G
  let C := (univ : Finset V) \ I
  let U := {v // v ∈ C}
  let H := G.induce (C : Set V)
  have hadj : ∀ x y : U, G.Adj x.val y.val ↔ H.Adj x y := by intros; rfl
  have hno : NoIsolates H := by
    intro v
    have hvI : v.val ∉ isolates G := (mem_sdiff.mp v.property).2
    have hex : ∃ u, G.Adj v.val u := by
      by_contra hn
      exact hvI ((mem_isolates G _).mpr hn)
    obtain ⟨u, hvu⟩ := hex
    have huI : u ∉ I := fun hu => (mem_isolates G u).mp hu ⟨v.val, hvu.symm⟩
    exact ⟨⟨u, mem_sdiff.mpr ⟨mem_univ _, huI⟩⟩, hvu⟩
  have hdegH : MaxDegreeLE H Δ := by
    intro v
    have hid := degreeIn_image H G (fun x : U => x.val) Subtype.val_injective hadj univ v
    have hs : neighbors G ((univ : Finset U).image Subtype.val) v.val ⊆ neighbors G univ v.val := by
      intro u hu
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hu).2⟩
    rw [← hid]
    exact (card_le_card hs).trans (hΔ v.val)
  obtain ⟨F, hFdom, hFdeg, hFcard⟩ := degenerate_upper_bound H Δ k hno hdegH
  let E := F.image (fun x : U => x.val)
  have hEdeg : DegenerateOn G k E := degenerate_image H G _ Subtype.val_injective hadj k F hFdeg
  have hIind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
    intro x hx y hy hxy
    exact (mem_isolates G x).mp hx ⟨y, hxy⟩
  have hcross : ∀ e ∈ E, ∀ i ∈ I, ¬ G.Adj e i := by
    intro e he i hi hei
    exact (mem_isolates G i).mp hi ⟨e, hei.symm⟩
  refine ⟨E ∪ I, ?_, degenerate_union_independent hEdeg hIind hcross, ?_⟩
  · intro v hv
    have hvI : v ∉ I := fun h => hv (mem_union_right E h)
    let x : U := ⟨v, mem_sdiff.mpr ⟨mem_univ _, hvI⟩⟩
    have hx : x ∉ F := by
      intro hh
      exact hv (mem_union_left I (mem_image.mpr ⟨x, hh, rfl⟩))
    obtain ⟨u, hu, hux⟩ := hFdom x hx
    exact ⟨u.val, mem_union_left I (mem_image.mpr ⟨u, hu, rfl⟩), hux⟩
  · have hEcard : E.card = F.card := card_image_of_injective _ Subtype.val_injective
    have hn : Fintype.card U = Fintype.card V - I.card := by
      change Fintype.card {v // v ∈ C} = _
      rw [Fintype.card_coe]
      dsimp [C]
      rw [card_sdiff_of_subset (subset_univ _), card_univ]
    have hi : I.card ≤ Fintype.card V := by
      have hh := card_le_card (subset_univ I)
      simpa using hh
    have hnr : (Fintype.card U : ℝ) = (Fintype.card V : ℝ) - I.card := by
      rw [hn, Nat.cast_sub hi]
    have hcard : ((E ∪ I).card : ℝ) ≤ (F.card : ℝ) + I.card := by
      have hh := card_union_le E I
      rw [hEcard] at hh
      exact_mod_cast hh
    change (F.card : ℝ) ≤ constant Δ k * (Fintype.card U : ℝ) at hFcard
    rw [hnr] at hFcard
    change ((E ∪ I).card : ℝ) ≤ (I.card : ℝ) + _
    linarith

def DominatesWithin (G : SimpleGraph V) (C F : Finset V) : Prop :=
  F ⊆ C ∧ ∀ v ∈ C, v ∉ F → ∃ u ∈ F, G.Adj u v

def HereditaryOn (P : Finset V → Prop) : Prop :=
  ∀ A B : Finset V, A ⊆ B → P B → P A

theorem feasibleWithin_card (G : SimpleGraph V) (C : Finset V) (P : Finset V → Prop)
    (hf : ∃ F, DominatesWithin G C F ∧ P F) :
    ∃ n : ℕ, ∃ F, DominatesWithin G C F ∧ P F ∧ F.card = n := by
  obtain ⟨F, hF, hPF⟩ := hf
  exact ⟨F.card, F, hF, hPF, rfl⟩

noncomputable def gammaWithin (G : SimpleGraph V) (C : Finset V) (P : Finset V → Prop)
    (hf : ∃ F, DominatesWithin G C F ∧ P F) : ℕ := by
  classical exact Nat.find (feasibleWithin_card G C P hf)

theorem gammaWithin_spec (G : SimpleGraph V) (C : Finset V) (P : Finset V → Prop)
    (hf : ∃ F, DominatesWithin G C F ∧ P F) :
    ∃ F, DominatesWithin G C F ∧ P F ∧ F.card = gammaWithin G C P hf := by
  classical exact Nat.find_spec (feasibleWithin_card G C P hf)

theorem gammaWithin_le (G : SimpleGraph V) (C : Finset V) (P : Finset V → Prop)
    (hf : ∃ F, DominatesWithin G C F ∧ P F) {F : Finset V}
    (hF : DominatesWithin G C F) (hPF : P F) : gammaWithin G C P hf ≤ F.card := by
  classical exact Nat.find_min' (feasibleWithin_card G C P hf) ⟨F, hF, hPF, rfl⟩

/-- Paper (27). gammaWithin is exactly minimization in the induced graph
after deleting the isolated vertices, with the same induced-set property P. -/
theorem isolated_additivity (G : SimpleGraph V) (P : Finset V → Prop)
    (hclosed : ClosedUnderIsolated G P) (hhered : HereditaryOn P)
    (hf : ∃ D, Dominates G D ∧ P D)
    (hfC : ∃ F, DominatesWithin G (univ \ isolates G) F ∧ P F) :
    gamma G P hf = (isolates G).card + gammaWithin G (univ \ isolates G) P hfC := by
  classical
  let I := isolates G
  let C := (univ : Finset V) \ I
  obtain ⟨D, hD, hPD, hDc⟩ := gamma_spec G P hf
  have hID : I ⊆ D := isolated_in_every_dominating hD
  have hDsmall : DominatesWithin G C (D \ I) := by
    constructor
    · exact fun v hv => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hv).2⟩
    · intro v hv hvnot
      have hvI := (mem_sdiff.mp hv).2
      have hvD : v ∉ D := fun hh => hvnot (mem_sdiff.mpr ⟨hh, hvI⟩)
      obtain ⟨u, hu, huv⟩ := hD v hvD
      have huI : u ∉ I := fun hh => (mem_isolates G u).mp hh ⟨v, huv⟩
      exact ⟨u, mem_sdiff.mpr ⟨hu, huI⟩, huv⟩
  have hPDsmall : P (D \ I) := hhered _ _ (sdiff_subset) hPD
  have hminC := gammaWithin_le G C P hfC hDsmall hPDsmall
  have hcardD := card_sdiff_add_card_eq_card hID
  obtain ⟨F, hF, hPF, hFc⟩ := gammaWithin_spec G C P hfC
  have hIind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
    intro x hx y hy hxy
    exact (mem_isolates G x).mp hx ⟨y, hxy⟩
  have hcross : ∀ f ∈ F, ∀ i ∈ I, ¬ G.Adj f i := by
    intro f hf i hi hfi
    exact (mem_isolates G i).mp hi ⟨f, hfi.symm⟩
  have hFI : Disjoint F I := Disjoint.mono_left hF.1 sdiff_disjoint
  have hPunion : P (F ∪ I) := hclosed.2 F I hPF hFI hIind hcross
  have hdomUnion : Dominates G (F ∪ I) := by
    intro v hv
    have hvI : v ∉ I := fun hh => hv (mem_union_right F hh)
    have hvF : v ∉ F := fun hh => hv (mem_union_left I hh)
    obtain ⟨u, hu, huv⟩ := hF.2 v (mem_sdiff.mpr ⟨mem_univ _, hvI⟩) hvF
    exact ⟨u, mem_union_left I hu, huv⟩
  have hmin := gamma_le G P hf hdomUnion hPunion
  rw [card_union_of_disjoint hFI, hFc] at hmin
  change gamma G P hf = I.card + gammaWithin G C P hfC
  omega

theorem within_feasible (G : SimpleGraph V) (P : Finset V → Prop)
    (hP : ClosedUnderIsolated G P) (C : Finset V) :
    ∃ F, DominatesWithin G C F ∧ P F := by
  classical
  obtain ⟨I, hIC, hind, hdom⟩ := independent_completion G C
  have hPI := hP.2 ∅ I hP.1 (by simp) hind (by simp)
  exact ⟨I, ⟨hIC, hdom⟩, by simpa using hPI⟩

/-- The hereditary and isolated-extension hypotheses alone establish
feasibility and give the exact additive identity; no extra selection input. -/
theorem isolated_additivity_closed (G : SimpleGraph V) (P : Finset V → Prop)
    (hP : ClosedUnderIsolated G P) (hhered : HereditaryOn P) :
    ∃ (hf : ∃ D, Dominates G D ∧ P D),
      gamma G P hf = (isolates G).card +
        gammaWithin G (univ \ isolates G) P (within_feasible G P hP _) := by
  obtain ⟨D, hD, hPD⟩ := within_feasible G P hP univ
  have hf : ∃ D, Dominates G D ∧ P D :=
    ⟨D, fun v hv => hD.2 v (mem_univ _) hv, hPD⟩
  exact ⟨hf, isolated_additivity G P hP hhered hf (within_feasible G P hP _)⟩

theorem degenerate_isolated_additivity (G : SimpleGraph V) (k : ℕ) :
    gamma G (DegenerateOn G k) (exists_degenerate_dominating G k) = (isolates G).card +
      gammaWithin G (univ \ isolates G) (DegenerateOn G k)
        (within_feasible G (DegenerateOn G k) (degenerate_closed G k) _) :=
  isolated_additivity G _ (degenerate_closed G k)
    (fun _ _ hsub hD => degenerate_mono hD hsub)
    (exists_degenerate_dominating G k) (within_feasible G _ (degenerate_closed G k) _)

theorem isolated_property_upper (G : SimpleGraph V) (Δ k : ℕ)
    (hΔ : MaxDegreeLE G Δ) (P : Finset V → Prop)
    (hL : ∀ D, DegenerateOn G k D → P D)
    (hf : ∃ D, Dominates G D ∧ P D) :
    (gamma G P hf : ℝ) ≤ (isolates G).card +
      constant Δ k * (Fintype.card V - ((isolates G).card : ℝ)) := by
  obtain ⟨D, hD, hdeg, hcard⟩ := isolated_upper_bound G Δ k hΔ
  have hmin : (gamma G P hf : ℝ) ≤ D.card := by
    exact_mod_cast gamma_le G P hf hD (hL D hdeg)
  exact hmin.trans hcard

end DominationTransfer
