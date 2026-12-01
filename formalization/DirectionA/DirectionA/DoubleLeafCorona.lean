import DirectionA.SingleLeaf
import DirectionA.HalfModelDegrees

namespace DirectionA
open Finset ForestBipartite DominationTransfer
variable {V : Type*} [Fintype V] [DecidableEq V]

def doubleLeafAdj (H : SimpleGraph V) : V × Option Bool → V × Option Bool → Prop
  | (v,none),(w,none) => H.Adj v w
  | (v,none),(w,some _) => v=w
  | (v,some _),(w,none) => v=w
  | (_,some _),(_,some _) => False

/-- Attach exactly two private leaves to each vertex of an arbitrary base. -/
def doubleLeafCorona (H : SimpleGraph V) : SimpleGraph (V × Option Bool) where
  Adj := doubleLeafAdj H
  symm := ⟨by
    rintro ⟨v,x⟩ ⟨w,y⟩ h
    cases x <;> cases y <;> first | exact H.adj_symm h | simpa [doubleLeafAdj,eq_comm] using h⟩
  loopless := ⟨by rintro ⟨v,x⟩; cases x; exact H.loopless.irrefl v; exact id⟩

instance doubleLeafCorona_decidable (H : SimpleGraph V) [DecidableRel H.Adj] :
    DecidableRel (doubleLeafCorona H).Adj := by
  rintro ⟨v,x⟩ ⟨w,y⟩
  cases x <;> cases y <;> dsimp [doubleLeafCorona,doubleLeafAdj] <;> infer_instance

noncomputable def doubleLeafSet (T : Finset V) : Finset (V × Option Bool) := by
  classical
  exact (T.image fun v => (v,(none:Option Bool))) ∪
    (((univ \ T).product (univ:Finset Bool)).image fun z => (z.1,some z.2))

@[simp] theorem mem_doubleLeafSet_core (T : Finset V) (v : V) :
    (v,none)∈doubleLeafSet T ↔ v∈T := by classical simp [doubleLeafSet]

@[simp] theorem mem_doubleLeafSet_leaf (T : Finset V) (v : V) (b : Bool) :
    (v,some b)∈doubleLeafSet T ↔ v∉T := by classical simp [doubleLeafSet]

theorem doubleLeafSet_card (T : Finset V) :
    (doubleLeafSet T).card=T.card+2*(Fintype.card V-T.card) := by
  classical
  have hdis : Disjoint (T.image fun v => (v,(none:Option Bool)))
      (((univ \ T).product (univ:Finset Bool)).image fun z => (z.1,some z.2)) := by
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
    obtain ⟨⟨w,b⟩,hb,he⟩ := mem_image.mp hw
    have hh := congrArg Prod.snd he
    cases hh
  rw [doubleLeafSet,card_union_of_disjoint hdis,
    card_image_of_injective _ (by intro v w he; exact congrArg Prod.fst he),
    card_image_of_injective _ (by
      rintro ⟨v,b⟩ ⟨w,c⟩ he
      have h₁ := congrArg Prod.fst he
      have h₂ := Option.some.inj (congrArg Prod.snd he)
      exact Prod.ext h₁ h₂),Finset.product_eq_sprod,card_product,
    card_sdiff_of_subset (subset_univ T),card_univ]
  simp [Nat.mul_comm]

theorem doubleLeafSet_dominates (H : SimpleGraph V) (T : Finset V) :
    Dominates (doubleLeafCorona H) (doubleLeafSet T) := by
  classical
  rintro ⟨v,x⟩ hv
  cases x with
  | none =>
    have hn : v∉T := by simpa using hv
    exact ⟨(v,some false),by simp [hn],rfl⟩
  | some b =>
    have hn : v∈T := Classical.not_not.mp (by simpa using hv)
    exact ⟨(v,none),by simp [hn],rfl⟩

theorem doubleLeafSet_forced (H : SimpleGraph V) {D : Finset (V × Option Bool)}
    (hD : Dominates (doubleLeafCorona H) D) :
    doubleLeafSet (univ.filter fun v => (v,none)∈D) ⊆ D := by
  classical
  rintro ⟨v,x⟩ hv
  cases x with
  | none => simpa using hv
  | some b =>
    have hn : (v,none)∉D := by simpa using hv
    by_contra hl
    obtain ⟨⟨w,y⟩,hw,hadj⟩ := hD (v,some b) hl
    cases y with
    | none =>
      have he : w=v := hadj
      subst w
      exact hn hw
    | some c => exact hadj

theorem doubleLeafSet_degenerate_iff (H : SimpleGraph V) (k : ℕ) (T : Finset V) :
    DegenerateOn (doubleLeafCorona H) k (doubleLeafSet T) ↔ DegenerateOn H k T := by
  classical
  have hinj : Function.Injective (fun v : V => (v,(none:Option Bool))) := by
    intro v w he
    exact congrArg Prod.fst he
  have hadj : ∀ v w, (doubleLeafCorona H).Adj (v,none) (w,none) ↔ H.Adj v w := by intros; rfl
  constructor
  · intro hD S hST hSne
    have hsub : S.image (fun v => (v,(none:Option Bool))) ⊆ doubleLeafSet T := by
      intro z hz
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hz
      exact (mem_doubleLeafSet_core T v).mpr (hST hv)
    obtain ⟨⟨v,x⟩,hv,hd⟩ := hD _ hsub (hSne.image _)
    obtain ⟨w,hw,he⟩ := mem_image.mp hv
    have h₁ : w=v := congrArg Prod.fst he
    have h₂ : (none:Option Bool)=x := congrArg Prod.snd he
    subst v
    subst x
    refine ⟨w,hw,?_⟩
    rwa [degreeIn_image H (doubleLeafCorona H) _ hinj hadj S w] at hd
  · intro hT
    have hCore := degenerate_image H (doubleLeafCorona H) _ hinj hadj k T hT
    unfold doubleLeafSet
    apply degenerate_union_independent hCore
    · rintro ⟨v,x⟩ hv ⟨w,y⟩ hw hEdge
      obtain ⟨⟨i,b⟩,hi,he⟩ := mem_image.mp hv
      obtain ⟨⟨j,c⟩,hj,hf⟩ := mem_image.mp hw
      cases he
      cases hf
      exact hEdge
    · intro x hx y hy hEdge
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
      obtain ⟨⟨w,b⟩,hw,rfl⟩ := mem_image.mp hy
      have he : v=w := hEdge
      exact (mem_sdiff.mp (mem_product.mp hw).1).2 (he ▸ hv)

theorem doubleLeafCorona_no_isolates (H : SimpleGraph V) : NoIsolates (doubleLeafCorona H) := by
  rintro ⟨v,x⟩
  cases x with
  | none => exact ⟨(v,some false),rfl⟩
  | some b => exact ⟨(v,none),rfl⟩

theorem doubleLeafCorona_core_degree (H : SimpleGraph V) (v : V) :
    degreeIn (doubleLeafCorona H) univ (v,none)=degreeIn H univ v+2 := by
  classical
  have he : neighbors (doubleLeafCorona H) univ (v,none) =
      insert (v,some false) (insert (v,some true)
        ((neighbors H univ v).image fun w => (w,(none:Option Bool)))) := by
    ext ⟨w,x⟩
    simp only [neighbors,mem_filter,mem_univ,true_and,mem_insert,mem_image,Prod.mk.injEq]
    cases x with
    | none => simp [doubleLeafCorona,doubleLeafAdj]
    | some b => cases b <;> simp [doubleLeafCorona,doubleLeafAdj,eq_comm]
  unfold degreeIn
  rw [he,card_insert_of_notMem (by simp),card_insert_of_notMem (by simp),
    card_image_of_injective _ (by intro i j hij; exact congrArg Prod.fst hij)]

theorem doubleLeafCorona_leaf_degree (H : SimpleGraph V) (v : V) (b : Bool) :
    degreeIn (doubleLeafCorona H) univ (v,some b)=1 := by
  classical
  have he : neighbors (doubleLeafCorona H) univ (v,some b)={(v,none)} := by
    ext ⟨w,x⟩
    simp only [neighbors,mem_filter,mem_univ,true_and,mem_singleton,Prod.mk.injEq]
    cases x <;> simp [doubleLeafCorona,doubleLeafAdj,eq_comm]
  simp [degreeIn,he]

theorem doubleLeaf_domination_lower (H : SimpleGraph V) {D : Finset (V × Option Bool)}
    (hD : Dominates (doubleLeafCorona H) D) : Fintype.card V≤D.card := by
  classical
  have hc := card_le_card (doubleLeafSet_forced H hD)
  rw [doubleLeafSet_card] at hc
  have ht := card_le_univ (univ.filter fun v => (v,none)∈D)
  omega

end DirectionA
