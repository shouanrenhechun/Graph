import DirectionA.DoubleLeafCorona
import DirectionA.OrdinaryDeficit
import DirectionA.SquareDomination
import DominationTransfer.Consistency

namespace DirectionA
open Finset ForestBipartite DominationTransfer

abbrev SquareDoubleVertex := (Bool × Bool) × Option Bool

/-- A four-cycle with two private pendant vertices at each core vertex. -/
def squareDoubleCorona : SimpleGraph SquareDoubleVertex := doubleLeafCorona squareGraph

theorem squareDoubleCorona_card : Fintype.card SquareDoubleVertex = 12 := by decide

theorem squareDoubleCorona_no_isolates : NoIsolates squareDoubleCorona :=
  doubleLeafCorona_no_isolates squareGraph

theorem squareDoubleCorona_maxDegree : MaxDegreeLE squareDoubleCorona 4 := by
  rintro ⟨v,i⟩
  cases i with
  | none =>
    change degreeIn (doubleLeafCorona squareGraph) univ (v,none) ≤ 4
    rw [doubleLeafCorona_core_degree, square_degree_exact]
  | some b =>
    change degreeIn (doubleLeafCorona squareGraph) univ (v,some b) ≤ 4
    rw [doubleLeafCorona_leaf_degree]
    decide

/-- A concrete two-colouring. The core uses checkerboard colours and each
leaf uses the colour opposite to its owner. -/
theorem squareDoubleCorona_bipartiteOn (D : Finset SquareDoubleVertex) :
    BipartiteOn squareDoubleCorona D := by
  let colour : SquareDoubleVertex → Fin 2
    | ((a,b),none) => if a=b then 0 else 1
    | ((a,b),some _) => if a=b then 1 else 0
  have hProper : ∀ v w : SquareDoubleVertex, squareDoubleCorona.Adj v w → colour v ≠ colour w := by
    rintro ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
    cases i <;> cases j <;> cases a <;> cases b <;> cases c <;> cases d <;>
      dsimp only [squareDoubleCorona,doubleLeafCorona,doubleLeafAdj,squareGraph,colour] <;> decide
  exact ⟨SimpleGraph.Coloring.mk (fun v : {v // v ∈ D} => colour v.val)
    (fun {v w} h => hProper v.val w.val h)⟩

theorem squareDoubleCorona_gammaBip : gammaBip squareDoubleCorona = 4 := by
  let T : Finset (Bool × Bool) := univ
  have hCard : (doubleLeafSet T).card = 4 := by rw [doubleLeafSet_card]; decide
  have hU := gammaBip_le (G := squareDoubleCorona) (D := doubleLeafSet T)
    ⟨doubleLeafSet_dominates squareGraph T,squareDoubleCorona_bipartiteOn _⟩
  obtain ⟨D,hD,hc⟩ := gammaBip_spec squareDoubleCorona
  have hL : 4 ≤ D.card := doubleLeaf_domination_lower squareGraph hD.1
  omega

theorem squareDoubleCorona_gammaOrd : gammaOrd squareDoubleCorona = 4 := by
  let T : Finset (Bool × Bool) := univ
  have hU := gamma_le squareDoubleCorona (fun _ => True)
    (exists_ordinary_dominating _) (doubleLeafSet_dominates squareGraph T) trivial
  change gammaOrd squareDoubleCorona ≤ (doubleLeafSet T).card at hU
  have hCard : (doubleLeafSet T).card = 4 := by rw [doubleLeafSet_card]; decide
  obtain ⟨D,hD,_,hc⟩ := gamma_spec squareDoubleCorona (fun _ => True) (exists_ordinary_dominating _)
  change D.card = gammaOrd squareDoubleCorona at hc
  have hL : 4 ≤ D.card := doubleLeaf_domination_lower squareGraph hD
  omega

private theorem squareDoubleCorona_restrict_degenerate (k : ℕ) (D : Finset SquareDoubleVertex)
    (hdom : Dominates squareDoubleCorona D) (hdeg : DegenerateOn squareDoubleCorona k D) :
    ∃ T : Finset (Bool × Bool), DegenerateOn squareGraph k T ∧ 8-T.card ≤ D.card := by
  classical
  let T := univ.filter fun v : Bool × Bool => (v,(none:Option Bool)) ∈ D
  have hSub : doubleLeafSet T ⊆ D := doubleLeafSet_forced squareGraph hdom
  refine ⟨T,(doubleLeafSet_degenerate_iff squareGraph k T).mp (degenerate_mono hdeg hSub),?_⟩
  have hCard := card_le_card hSub
  rw [doubleLeafSet_card, show Fintype.card (Bool × Bool) = 4 by decide] at hCard
  omega

theorem squareDoubleCorona_gammaForest : gammaForest squareDoubleCorona = 5 := by
  let T : Finset (Bool × Bool) := {(false,false),(false,true),(true,false)}
  let rank : Bool × Bool → ℕ := fun v => (if v.1 then 2 else 0) + (if v.2 then 1 else 0)
  have hInj : Function.Injective rank := by dsimp [Function.Injective,rank]; decide
  have hOrd : OneEarlier squareGraph rank T := by dsimp [OneEarlier,squareGraph,rank,T]; decide
  have hDg := forest_degenerate_one (oneEarlier_forest hInj hOrd)
  have hForest := degenerate_one_forest ((doubleLeafSet_degenerate_iff squareGraph 1 T).mpr hDg)
  have hU := gammaForest_le (G := squareDoubleCorona) (D := doubleLeafSet T)
    ⟨doubleLeafSet_dominates squareGraph T,hForest⟩
  have hCard : (doubleLeafSet T).card = 5 := by rw [doubleLeafSet_card]; decide
  obtain ⟨D,hD,hc⟩ := gammaForest_spec squareDoubleCorona
  obtain ⟨S,hS,hCost⟩ := squareDoubleCorona_restrict_degenerate 1 D hD.1 (forest_degenerate_one hD.2)
  have hProper : S ≠ univ := by
    rintro rfl
    obtain ⟨v,_,h₁⟩ := hS univ (subset_refl _) (univ_nonempty)
    rw [square_degree_exact] at h₁
    omega
  have hThree : S.card < 4 := S.card_lt_iff_ne_univ.mpr hProper
  omega

theorem squareDoubleCorona_strict_gap : gammaBip squareDoubleCorona < gammaForest squareDoubleCorona := by
  rw [squareDoubleCorona_gammaBip,squareDoubleCorona_gammaForest]
  decide

/-- The extremal constants at degree four coincide, even though the two
domination numbers differ on this degree-four graph. -/
theorem squareDoubleCorona_shared_supremum_gap :
    cForest 4 = cBip 4 ∧ gammaBip squareDoubleCorona < gammaForest squareDoubleCorona := by
  obtain ⟨hf,hb⟩ := ForestBipartite.main_exact_constant 4 (by decide)
  exact ⟨hf.trans hb.symm,squareDoubleCorona_strict_gap⟩

theorem squareDoubleCorona_gammaK_one : gammaK squareDoubleCorona 1 = 5 :=
  (gamma_forest_consistency squareDoubleCorona).trans squareDoubleCorona_gammaForest

theorem squareDoubleCorona_gammaK_of_two_le (k : ℕ) (hk : 2 ≤ k) :
    gammaK squareDoubleCorona k = 4 := by
  classical
  let T : Finset (Bool × Bool) := univ
  have hDeg : DegenerateOn squareGraph k T := by
    intro S _ hS
    obtain ⟨v,hv⟩ := hS
    refine ⟨v,hv,?_⟩
    have hSub : neighbors squareGraph S v ⊆ neighbors squareGraph univ v := by
      intro w hw
      exact mem_filter.mpr ⟨mem_univ w,(mem_filter.mp hw).2⟩
    exact (card_le_card hSub).trans ((square_degree_and_no_isolates.1 v).trans hk)
  have hU := gamma_le squareDoubleCorona (DegenerateOn squareDoubleCorona k)
    (exists_degenerate_dominating _ k) (doubleLeafSet_dominates squareGraph T)
    ((doubleLeafSet_degenerate_iff squareGraph k T).mpr hDeg)
  change gammaK squareDoubleCorona k ≤ (doubleLeafSet T).card at hU
  have hCard : (doubleLeafSet T).card = 4 := by rw [doubleLeafSet_card]; decide
  obtain ⟨D,hD,_,hc⟩ := gamma_spec squareDoubleCorona (DegenerateOn squareDoubleCorona k)
    (exists_degenerate_dominating _ k)
  change D.card = gammaK squareDoubleCorona k at hc
  have hL : 4 ≤ D.card := doubleLeaf_domination_lower squareGraph hD
  omega

theorem squareDoubleCorona_gammaK_zero : gammaK squareDoubleCorona 0 = 6 := by
  let T : Finset (Bool × Bool) := {(false,false),(true,true)}
  have hInd : ∀ x ∈ T, ∀ y ∈ T, ¬ squareGraph.Adj x y := by dsimp [T,squareGraph]; decide
  have hDg := (degenerate_zero_iff_independent squareGraph T).mpr hInd
  have hU := gamma_le squareDoubleCorona (DegenerateOn squareDoubleCorona 0)
    (exists_degenerate_dominating _ 0) (doubleLeafSet_dominates squareGraph T)
    ((doubleLeafSet_degenerate_iff squareGraph 0 T).mpr hDg)
  change gammaK squareDoubleCorona 0 ≤ (doubleLeafSet T).card at hU
  have hCard : (doubleLeafSet T).card = 6 := by rw [doubleLeafSet_card]; decide
  obtain ⟨D,hD,hdeg,hc⟩ := gamma_spec squareDoubleCorona (DegenerateOn squareDoubleCorona 0)
    (exists_degenerate_dominating _ 0)
  change D.card = gammaK squareDoubleCorona 0 at hc
  obtain ⟨S,hS,hCost⟩ := squareDoubleCorona_restrict_degenerate 0 D hD hdeg
  have hCap : ∀ A : Finset (Bool × Bool),
      (∀ x ∈ A, ∀ y ∈ A, ¬ squareGraph.Adj x y) → A.card ≤ 2 := by
    dsimp [squareGraph]
    decide
  have hTwo := hCap S ((degenerate_zero_iff_independent squareGraph S).mp hS)
  omega

end DirectionA
