import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

/-!
# Definitions for forest and bipartite domination

The paper's graphs are finite simple graphs. A selected vertex need not have
a selected neighbour. Forest means the actual induced graph is acyclic.
-/

namespace ForestBipartite

open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

def Dominates (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v ∉ D, ∃ u ∈ D, G.Adj u v

def ForestOn (G : SimpleGraph V) (D : Finset V) : Prop :=
  (G.induce (D : Set V)).IsAcyclic

def BipartiteOn (G : SimpleGraph V) (D : Finset V) : Prop :=
  (G.induce (D : Set V)).Colorable 2

def ForestDominating (G : SimpleGraph V) (D : Finset V) : Prop :=
  Dominates G D ∧ ForestOn G D

def BipartiteDominating (G : SimpleGraph V) (D : Finset V) : Prop :=
  Dominates G D ∧ BipartiteOn G D

def NoIsolates (G : SimpleGraph V) : Prop := ∀ v, ∃ u, G.Adj v u

noncomputable def neighbors (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V :=
  by classical exact S.filter (G.Adj v)

noncomputable def degreeIn (G : SimpleGraph V) (S : Finset V) (v : V) : ℕ :=
  (neighbors G S v).card

def MaxDegreeLE (G : SimpleGraph V) (Δ : ℕ) : Prop :=
  ∀ v, degreeIn G univ v ≤ Δ

/-- A finite order certificate for an induced forest. -/
def OneEarlier (G : SimpleGraph V) (rank : V → ℕ) (D : Finset V) : Prop :=
  ∀ v ∈ D, ∀ x ∈ D, ∀ y ∈ D,
    G.Adj v x → G.Adj v y → rank x < rank v → rank y < rank v → x = y

theorem oneEarlier_mono {G : SimpleGraph V} {rank : V → ℕ} {A B : Finset V}
    (h : OneEarlier G rank B) (hAB : A ⊆ B) : OneEarlier G rank A := by
  intro v hv x hx y hy
  exact h v (hAB hv) x (hAB hx) y (hAB hy)

theorem oneEarlier_insert_isolated {G : SimpleGraph V} {rank : V → ℕ}
    {A : Finset V} {z : V} (hA : OneEarlier G rank A)
    (hz : ∀ a ∈ A, ¬ G.Adj z a) : OneEarlier G rank (insert z A) := by
  intro v hv x hx y hy hvx hvy hrx hry
  rcases mem_insert.mp hv with rfl | hvA
  · rcases mem_insert.mp hx with rfl | hx
    · exact (hvx.ne rfl).elim
    · exact (hz x hx hvx).elim
  · have hxA : x ∈ A := by
      rcases mem_insert.mp hx with rfl | hx
      · exact (hz v hvA hvx.symm).elim
      · exact hx
    have hyA : y ∈ A := by
      rcases mem_insert.mp hy with rfl | hy
      · exact (hz v hvA hvy.symm).elim
      · exact hy
    exact hA v hvA x hxA y hyA hvx hvy hrx hry

theorem oneEarlier_union_independent {G : SimpleGraph V} {rank : V → ℕ}
    {A J : Finset V} (hA : OneEarlier G rank A)
    (hJ : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y)
    (hcross : ∀ a ∈ A, ∀ j ∈ J, ¬ G.Adj a j) :
    OneEarlier G rank (A ∪ J) := by
  intro v hv x hx y hy hvx hvy hrx hry
  have hvA : v ∈ A := by
    rcases mem_union.mp hv with hv | hv
    · exact hv
    · rcases mem_union.mp hx with hx | hx
      · exact (hcross x hx v hv hvx.symm).elim
      · exact (hJ v hv x hx hvx).elim
  have hxA : x ∈ A := by
    rcases mem_union.mp hx with hx | hx
    · exact hx
    · exact (hcross v hvA x hx hvx).elim
  have hyA : y ∈ A := by
    rcases mem_union.mp hy with hy | hy
    · exact hy
    · exact (hcross v hvA y hy hvy).elim
  exact hA v hvA x hxA y hyA hvx hvy hrx hry

/-- The order certificate rules out every cycle in the induced graph. -/
theorem oneEarlier_forest {G : SimpleGraph V} {rank : V → ℕ}
    (hinj : Function.Injective rank) {D : Finset V}
    (hD : OneEarlier G rank D) : ForestOn G D := by
  classical
  intro v p hp
  obtain ⟨x, hx, hmax⟩ := p.support.toFinset.exists_max_image
    (fun z => rank z.val) ⟨v, by simp⟩
  have hx' : x ∈ p.support := List.mem_toFinset.mp hx
  let q := p.rotate x hx'
  have hq : q.IsCycle := hp.rotate hx'
  have hxs : rank q.snd.val < rank x.val := by
    have hm := hmax q.snd (List.mem_toFinset.mpr
      ((p.mem_support_rotate_iff x hx').mp (q.getVert_mem_support 1)))
    have hn : rank q.snd.val ≠ rank x.val := by
      intro he
      have he' : q.snd = x := Subtype.ext (hinj he)
      exact (q.adj_snd hq.not_nil).ne he'.symm
    exact lt_of_le_of_ne hm hn
  have hxp : rank q.penultimate.val < rank x.val := by
    have hm := hmax q.penultimate (List.mem_toFinset.mpr
      ((p.mem_support_rotate_iff x hx').mp (q.getVert_mem_support (q.length - 1))))
    have hn : rank q.penultimate.val ≠ rank x.val := by
      intro he
      have he' : q.penultimate = x := Subtype.ext (hinj he)
      exact (q.adj_penultimate hq.not_nil).ne he'
    exact lt_of_le_of_ne hm hn
  have he : q.snd = q.penultimate := Subtype.ext
    (hD x.val x.property q.snd.val q.snd.property
      q.penultimate.val q.penultimate.property
      (q.adj_snd hq.not_nil) (q.adj_penultimate hq.not_nil).symm hxs hxp)
  exact hq.snd_ne_penultimate he

theorem forest_bipartite {G : SimpleGraph V} {D : Finset V}
    (h : ForestOn G D) : BipartiteOn G D := h.colorable_two

theorem forestDominating_bipartite {G : SimpleGraph V} {D : Finset V}
    (h : ForestDominating G D) : BipartiteDominating G D :=
  ⟨h.1, forest_bipartite h.2⟩

end ForestBipartite
