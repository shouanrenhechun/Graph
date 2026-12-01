import DirectionA.ExactGraphGain

namespace DirectionA
open Finset ForestBipartite DominationTransfer MeasureTheory
open scoped BigOperators Interval

abbrev PatternVertices (c u v : ℕ) := Fin c ⊕ (Fin u ⊕ Fin v)

def patternCommon (c u v : ℕ) : Finset (PatternVertices c u v) :=
  univ.image (fun x : Fin c => Sum.inl x)
def patternLeft (c u v : ℕ) : Finset (PatternVertices c u v) :=
  univ.image (fun x : Fin u => Sum.inr (Sum.inl x))
def patternRight (c u v : ℕ) : Finset (PatternVertices c u v) :=
  univ.image (fun x : Fin v => Sum.inr (Sum.inr x))

theorem pattern_blocks_card (c u v : ℕ) :
    (patternCommon c u v).card = c ∧ (patternLeft c u v).card = u ∧ (patternRight c u v).card = v := by
  have hc : Function.Injective (fun x : Fin c => (Sum.inl x : PatternVertices c u v)) := by
    intro x y h; cases h; rfl
  have hu : Function.Injective (fun x : Fin u => (Sum.inr (Sum.inl x) : PatternVertices c u v)) := by
    intro x y h; cases h; rfl
  have hv : Function.Injective (fun x : Fin v => (Sum.inr (Sum.inr x) : PatternVertices c u v)) := by
    intro x y h; cases h; rfl
  simp only [patternCommon, patternLeft, patternRight, card_image_of_injective _ hc,
    card_image_of_injective _ hu, card_image_of_injective _ hv, card_univ, Fintype.card_fin, and_self]

theorem pattern_blocks_disjoint (c u v : ℕ) :
    Disjoint (patternCommon c u v) (patternLeft c u v) ∧
    Disjoint (patternCommon c u v) (patternRight c u v) ∧
    Disjoint (patternLeft c u v) (patternRight c u v) := by
  refine ⟨disjoint_left.mpr ?_, disjoint_left.mpr ?_, disjoint_left.mpr ?_⟩
  · intro x hx hy
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, h⟩ := mem_image.mp hy
    cases h
  · intro x hx hy
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, h⟩ := mem_image.mp hy
    cases h
  · intro x hx hy
    obtain ⟨a, _, rfl⟩ := mem_image.mp hx
    obtain ⟨b, _, h⟩ := mem_image.mp hy
    cases h

theorem shared_union_inter {V : Type*} [DecidableEq V] (C U W : Finset V)
    (hCU : Disjoint C U) (hCW : Disjoint C W) (hUW : Disjoint U W) :
    (C ∪ U) ∩ (C ∪ W) = C := by
  rw [inter_union_distrib_left, union_inter_distrib_right, union_inter_distrib_right]
  simp only [inter_self, disjoint_iff_inter_eq_empty.mp hCU.symm,
    disjoint_iff_inter_eq_empty.mp hCW, disjoint_iff_inter_eq_empty.mp hUW, union_empty]

theorem shared_union_sdiff {V : Type*} [DecidableEq V] (C U W : Finset V)
    (hCU : Disjoint C U) (hUW : Disjoint U W) : (C ∪ U) \ (C ∪ W) = U := by
  ext x
  simp only [mem_sdiff, mem_union]
  constructor
  · rintro ⟨hx | hx, hn⟩
    · exact (hn (Or.inl hx)).elim
    · exact hx
  · intro hx
    refine ⟨Or.inr hx, ?_⟩
    rintro (hc | hw)
    · exact disjoint_left.mp hCU hc hx
    · exact disjoint_left.mp hUW hx hw

def patternA (c u v : ℕ) : Finset (PatternVertices c u v) := patternCommon c u v ∪ patternLeft c u v
def patternB (c u v : ℕ) : Finset (PatternVertices c u v) := patternCommon c u v ∪ patternRight c u v

theorem pattern_sets_card (c u v : ℕ) :
    (patternA c u v ∩ patternB c u v).card = c ∧
    (patternA c u v \ patternB c u v).card = u ∧
    (patternB c u v \ patternA c u v).card = v ∧
    (patternA c u v).card = c + u ∧ (patternB c u v).card = c + v ∧
    (patternA c u v ∪ patternB c u v).card = c + u + v := by
  have hd := pattern_blocks_disjoint c u v
  have hc := pattern_blocks_card c u v
  have hI := shared_union_inter _ _ _ hd.1 hd.2.1 hd.2.2
  have hU := shared_union_sdiff _ _ _ hd.1 hd.2.2
  have hW := shared_union_sdiff _ _ _ hd.2.1 hd.2.2.symm
  have hT : patternA c u v ∪ patternB c u v = patternCommon c u v ∪ patternLeft c u v ∪ patternRight c u v := by
    ext x
    simp only [patternA, patternB, mem_union]
    tauto
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change ((patternCommon c u v ∪ patternLeft c u v) ∩ (patternCommon c u v ∪ patternRight c u v)).card = c
    rw [hI, hc.1]
  · change ((patternCommon c u v ∪ patternLeft c u v) \ (patternCommon c u v ∪ patternRight c u v)).card = u
    rw [hU, hc.2.1]
  · change ((patternCommon c u v ∪ patternRight c u v) \ (patternCommon c u v ∪ patternLeft c u v)).card = v
    rw [hW, hc.2.2]
  · rw [patternA, card_union_of_disjoint hd.1, hc.1, hc.2.1]
  · rw [patternB, card_union_of_disjoint hd.2.1, hc.1, hc.2.2]
  · rw [hT, card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd.2.1, hd.2.2⟩),
      card_union_of_disjoint hd.1, hc.1, hc.2.1, hc.2.2]

noncomputable def jointPatternGain (c u v k : ℕ) (a b : ℝ) : ℝ :=
  (a / ((c + u : ℕ) + 1 : ℝ) + b / ((c + v : ℕ) + 1 : ℝ) -
    2 * min a b * jointPatternProbability c u v k) / ((c + u + v : ℕ) + 2 : ℝ)

theorem pattern_integral_eq_gain (c u v k : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hkA : k ≤ c + u) (hkB : k ≤ c + v) :
    (∫ t : ℝ in 0..1, prefixMixture
      (fun S => |thresholdDifference (patternA c u v) (patternB c u v) k a b S|)
      (patternA c u v ∪ patternB c u v) t) / ((c + u + v : ℕ) + 2 : ℝ) =
      jointPatternGain c u v k a b := by
  have hc := pattern_sets_card c u v
  rw [threshold_integral_exact _ _ k a b ha hb (by omega) (by omega),
    hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1]
  rfl

/-- Every abstract non-twin three-block pattern has the same positive lower
bound as actual graph edges. All allowed patterns are covered, even those
not occurring in any particular input graph. -/
theorem jointPatternGain_uniform_lower (c u v k D : ℕ) (a b wmin : ℝ)
    (huD : 2 * k + 2 ≤ c + u + 1) (hvD : 2 * k + 2 ≤ c + v + 1)
    (hu : c + u + 1 ≤ D) (hv : c + v + 1 ≤ D)
    (hr : c + u + v + 2 ≤ 2 * D) (hne : 0 < u ∨ 0 < v)
    (hw : 0 ≤ wmin) (hwa : wmin ≤ a) (hwb : wmin ≤ b) :
    uniformSwitchCoefficient D k wmin ≤ jointPatternGain c u v k a b := by
  let A := patternA c u v
  let B := patternB c u v
  let T := A ∪ B
  have hc := pattern_sets_card c u v
  have hI := pattern_integral_eq_gain c u v k a b (hw.trans hwa) (hw.trans hwb) (by omega) (by omega)
  have hlow : (if 0 < u then a * switchIntegral (c + u + 1) k else b * switchIntegral (c + v + 1) k) ≤
      ∫ t : ℝ in 0..1, prefixMixture (fun S => |thresholdDifference A B k a b S|) T t := by
    split_ifs with hupos
    · obtain ⟨x, hx⟩ := card_pos.mp (by rw [hc.2.1]; exact hupos : 0 < (A \ B).card)
      have hh := threshold_integral_lower T A B subset_union_left (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2 k a b (hw.trans hwa)
      simpa only [show A.card = c + u from hc.2.2.2.1] using hh
    · have hvpos : 0 < v := hne.resolve_left hupos
      obtain ⟨x, hx⟩ := card_pos.mp (by rw [hc.2.2.1]; exact hvpos : 0 < (B \ A).card)
      have hh := threshold_integral_lower T B A subset_union_right (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2 k b a (hw.trans hwb)
      have hf : (fun S => |thresholdDifference B A k b a S|) = (fun S => |thresholdDifference A B k a b S|) := by
        funext S
        exact abs_sub_comm _ _
      rw [hf] at hh
      simpa only [show B.card = c + v from hc.2.2.2.2.1] using hh
  have hdiv := div_le_div_of_nonneg_right hlow (by positivity : (0 : ℝ) ≤ ((c + u + v : ℕ) + 2 : ℝ))
  rw [hI] at hdiv
  by_cases hup : 0 < u
  · rw [ite_eq_left hup] at hdiv
    have hstep := uniform_switch_gain_lower D (c + u + 1) k (c + u + v + 2) a wmin huD hu (by omega) hr hw hwa
    norm_num only [Nat.cast_add, Nat.cast_ofNat] at hstep hdiv
    exact hstep.trans hdiv
  · rw [ite_eq_right hup] at hdiv
    have hstep := uniform_switch_gain_lower D (c + v + 1) k (c + u + v + 2) b wmin hvD hv (by omega) hr hw hwb
    norm_num only [Nat.cast_add, Nat.cast_ofNat] at hstep hdiv
    exact hstep.trans hdiv

end DirectionA
