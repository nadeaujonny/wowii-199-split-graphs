module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Fintype.Card

/-!
# Definitions

The two graph invariants used in WOWII Conjecture 199, copied verbatim from the
Formal Conjectures repository (`FormalConjecturesForMathlib/Combinatorics/SimpleGraph`).
-/

@[expose] public section

namespace Wowii199

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `largestInducedTreeSize G` is the number of vertices in a largest induced subtree of `G`.
A tree is a connected acyclic graph; an induced tree is an induced subgraph that is a tree.
Copied verbatim from `SimpleGraph.largestInducedTreeSize` in Formal Conjectures. -/
noncomputable def largestInducedTreeSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, s.card = n ∧ (G.induce (s : Set α)).IsTree }

omit [DecidableEq α] in
/-- The vertex connectivity of a finite graph: the minimum number of vertices whose removal
leaves a disconnected graph, with the complete-graph convention of $|V| - 1$.
Graphs with at most one vertex have vertex connectivity zero.
Copied verbatim from `SimpleGraph.vertexConnectivity` in Formal Conjectures. -/
noncomputable def vertexConnectivity (G : SimpleGraph α) : ℕ :=
  open scoped Classical in
  if Fintype.card α ≤ 1 then 0
  else sInf {k | ∃ S : Finset α, S.card = k ∧
    (¬(G.induce ((S : Set α)ᶜ)).Connected ∨ S.card = Fintype.card α - 1)}

end Wowii199
