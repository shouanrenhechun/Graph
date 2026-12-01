import DirectionA.NoncriticalDeficitTransfer

namespace DirectionA
open Finset ForestBipartite DominationTransfer
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev SavingTriple (V : Type*) := V × V × V

def SavingWitness {G : SimpleGraph V} (M : PerfectPairing G) (c : SavingTriple V) : Prop :=
  c.2.1 ≠ c.1 ∧ c.2.1 ≠ M.mate c.1 ∧ c.2.2 ≠ c.1 ∧ c.2.2 ≠ M.mate c.1 ∧
    G.Adj c.1 c.2.1 ∧ G.Adj (M.mate c.1) c.2.2 ∧ M.mate c.2.1 ≠ c.2.2

def savingChosen (c : SavingTriple V) : Finset V := {c.2.1,c.2.2}
def savingTarget {G : SimpleGraph V} (M : PerfectPairing G) (c : SavingTriple V) : Finset V :=
  {c.1,M.mate c.1}
def savingSupport {G : SimpleGraph V} (M : PerfectPairing G) (c : SavingTriple V) : Finset V :=
  (savingTarget M c ∪ savingChosen c) ∪ (savingChosen c).image M.mate

theorem ordinarySaving_iff_witness {G : SimpleGraph V} (M : PerfectPairing G) (u : V) :
    OrdinarySaving M u ↔ ∃ c : SavingTriple V, c.1 = u ∧ SavingWitness M c := by
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨(u,x,y),rfl,h⟩
  · rintro ⟨⟨v,x,y⟩,he,h⟩
    change v = u at he
    subst v
    exact ⟨x,y,h⟩

theorem saving_target_card {G : SimpleGraph V} (M : PerfectPairing G) (c : SavingTriple V) :
    (savingTarget M c).card = 2 := by
  simp [savingTarget,(pairing_no_fixed M c.1).symm]

theorem saving_chosen_card (c : SavingTriple V) : (savingChosen c).card ≤ 2 :=
  (card_insert_le _ _).trans (by simp)

theorem saving_target_closed {G : SimpleGraph V} (M : PerfectPairing G) (c : SavingTriple V) :
    ∀ v ∈ savingTarget M c, M.mate v ∈ savingTarget M c := by
  intro v hv
  simp only [savingTarget,mem_insert,mem_singleton] at hv ⊢
  rcases hv with hv | hv <;> subst v
  · exact Or.inr rfl
  · exact Or.inl (M.involutive c.1)

theorem saving_target_subset_support {G : SimpleGraph V} (M : PerfectPairing G) (c : SavingTriple V) :
    savingTarget M c ⊆ savingSupport M c := fun _ h => mem_union_left _ (mem_union_left _ h)

theorem saving_chosen_subset_support {G : SimpleGraph V} (M : PerfectPairing G) (c : SavingTriple V) :
    savingChosen c ⊆ savingSupport M c := fun _ h => mem_union_left _ (mem_union_right _ h)

theorem saving_chosen_mate_subset_support {G : SimpleGraph V} (M : PerfectPairing G)
    (c : SavingTriple V) {v : V} (hv : v ∈ savingChosen c) : M.mate v ∈ savingSupport M c :=
  mem_union_right _ (mem_image.mpr ⟨v,hv,rfl⟩)

theorem saving_support_closed {G : SimpleGraph V} (M : PerfectPairing G) (c : SavingTriple V) :
    ∀ v ∈ savingSupport M c, M.mate v ∈ savingSupport M c := by
  intro v hv
  rcases mem_union.mp hv with hv | hv
  · rcases mem_union.mp hv with hr | hs
    · exact saving_target_subset_support M c (saving_target_closed M c v hr)
    · exact saving_chosen_mate_subset_support M c hs
  · obtain ⟨w,hw,he⟩ := mem_image.mp hv
    rw [← he,M.involutive w]
    exact saving_chosen_subset_support M c hw

theorem saving_support_card {G : SimpleGraph V} (M : PerfectPairing G) (c : SavingTriple V) :
    (savingSupport M c).card ≤ 6 := by
  have h1 := card_union_le (savingTarget M c) (savingChosen c)
  have h2 := card_union_le (savingTarget M c ∪ savingChosen c) ((savingChosen c).image M.mate)
  rw [card_image_of_injective _ M.involutive.injective] at h2
  have ht := saving_target_card M c
  have hs := saving_chosen_card c
  change (savingTarget M c ∪ savingChosen c ∪ (savingChosen c).image M.mate).card ≤ 6
  omega

theorem saving_witness_properties {G : SimpleGraph V} (M : PerfectPairing G) (c : SavingTriple V)
    (h : SavingWitness M c) :
    (∀ v ∈ savingChosen c, M.mate v ∉ savingChosen c) ∧
    Disjoint (savingChosen c) (savingTarget M c) ∧
    (∀ v ∈ savingTarget M c, ∃ s ∈ savingChosen c, G.Adj s v) := by
  rcases c with ⟨u,x,y⟩
  obtain ⟨hxu,hxv,hyu,hyv,hux,hvy,hxy⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro s hs
    simp only [savingChosen,mem_insert,mem_singleton,not_or] at hs ⊢
    rcases hs with hs | hs <;> subst s
    · exact ⟨pairing_no_fixed M x,hxy⟩
    · refine ⟨?_,pairing_no_fixed M y⟩
      intro he
      have hh := congrArg M.mate he
      rw [M.involutive y] at hh
      exact hxy hh.symm
  · apply disjoint_left.mpr
    intro s hs hr
    simp only [savingChosen,mem_insert,mem_singleton] at hs
    simp only [savingTarget,mem_insert,mem_singleton] at hr
    rcases hs with hs | hs <;> subst s
    · exact hr.elim hxu hxv
    · exact hr.elim hyu hyv
  · intro v hv
    simp only [savingTarget,mem_insert,mem_singleton] at hv
    rcases hv with hv | hv <;> subst v
    · exact ⟨x,by simp [savingChosen],hux.symm⟩
    · exact ⟨y,by simp [savingChosen],hvy.symm⟩

end DirectionA
