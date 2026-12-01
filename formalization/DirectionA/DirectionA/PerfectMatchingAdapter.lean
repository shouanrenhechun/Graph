import DirectionA.MatchingForcedSelection
import Mathlib.Combinatorics.SimpleGraph.Matching

namespace DirectionA
variable {V : Type*} {G : SimpleGraph V}

/-- The spanning subgraph whose only neighbor at each vertex is its prescribed partner. -/
def PerfectPairing.toSubgraph (P : PerfectPairing G) : G.Subgraph where
  verts := Set.univ
  Adj v w := w = P.mate v
  adj_sub := by
    rintro v _ rfl
    exact P.adjacent v
  edge_vert := by intros; exact Set.mem_univ _
  symm := ⟨by
    rintro v _ rfl
    exact (P.involutive v).symm⟩

theorem PerfectPairing.toSubgraph_isPerfectMatching (P : PerfectPairing G) :
    P.toSubgraph.IsPerfectMatching :=
  SimpleGraph.Subgraph.isPerfectMatching_iff.mpr fun v =>
    ⟨P.mate v, rfl, fun _ h => h⟩

/-- Recover a partner map from the unique incident matching edge at every vertex. -/
noncomputable def perfectPairingOfMatching (M : G.Subgraph) (hM : M.IsPerfectMatching) :
    PerfectPairing G := by
  let h := SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM
  let f : V → V := fun v => (h v).choose
  have hf (v : V) : M.Adj v (f v) := (h v).choose_spec.1
  exact ⟨f, fun v => hM.1.eq_of_adj_left (hf (f v)) (hf v).symm,
    fun v => M.adj_sub (hf v)⟩

theorem perfectPairingOfMatching_mate_adj (M : G.Subgraph) (hM : M.IsPerfectMatching) (v : V) :
    M.Adj v ((perfectPairingOfMatching M hM).mate v) :=
  ((SimpleGraph.Subgraph.isPerfectMatching_iff.mp hM) v).choose_spec.1

private theorem pairing_eq_of_mate_eq {P Q : PerfectPairing G} (h : P.mate = Q.mate) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

/-- Partner involutions and mathlib perfect matching subgraphs encode identical data. -/
noncomputable def perfectPairingEquivPerfectMatching (G : SimpleGraph V) :
    PerfectPairing G ≃ {M : G.Subgraph // M.IsPerfectMatching} where
  toFun P := ⟨P.toSubgraph, P.toSubgraph_isPerfectMatching⟩
  invFun M := perfectPairingOfMatching M.val M.property
  left_inv P := by
    exact pairing_eq_of_mate_eq <| funext
      (perfectPairingOfMatching_mate_adj P.toSubgraph P.toSubgraph_isPerfectMatching)
  right_inv M := by
    apply Subtype.ext
    apply SimpleGraph.Subgraph.ext
    · exact Set.ext fun v => ⟨fun _ => M.property.2 v, fun _ => Set.mem_univ _⟩
    · funext v w
      apply propext
      change w = (perfectPairingOfMatching M.val M.property).mate v ↔ M.val.Adj v w
      have h := perfectPairingOfMatching_mate_adj M.val M.property v
      exact ⟨fun e => e.symm ▸ h, fun h' => M.property.1.eq_of_adj_left h' h⟩

theorem nonempty_perfectPairing_iff_exists_isPerfectMatching (G : SimpleGraph V) :
    Nonempty (PerfectPairing G) ↔ ∃ M : G.Subgraph, M.IsPerfectMatching :=
  ⟨fun ⟨P⟩ => ⟨P.toSubgraph, P.toSubgraph_isPerfectMatching⟩,
    fun ⟨M, hM⟩ => ⟨perfectPairingOfMatching M hM⟩⟩

end DirectionA
