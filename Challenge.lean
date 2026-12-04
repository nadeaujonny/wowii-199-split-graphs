module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Fintype.Card

/-!
# WOWII Conjecture 199 on split graphs

Conjecture 199 of *Written on the Wall II* (E. DeLaViña, Graffiti.pc): if `G` is a connected
graph on more than one vertex with $\mathrm{tree}(G) - 2 \le \kappa(G)$, then `G` has a
Hamiltonian path. Here $\mathrm{tree}(G)$ is the order of a largest induced tree and
$\kappa(G)$ is the vertex connectivity. The conjecture is open; it is stated in Lean in
Formal Conjectures (`FormalConjectures/WrittenOnTheWallII/GraphConjecture199.lean`).

This file states the special case of split graphs whose independent side has at least two more
vertices than the clique side. Such graphs have no Hamiltonian path, and we show that they never
satisfy the hypothesis. The definitions are copied verbatim from Formal Conjectures.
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

namespace Wowii199

open SimpleGraph

/-- **Split-graph lemma.** Let `G` be a connected graph whose vertices split into a clique `K`
and an independent set `I` with $|I| \ge |K| + 2$. Then the largest induced tree of `G` has at
least $\kappa(G) + 3$ vertices. -/
theorem vertexConnectivity_add_three_le_largestInducedTreeSize
    {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) (K I : Finset α)
    (hcover : ∀ v, v ∈ K ∨ v ∈ I) (hdisj : Disjoint K I)
    (hK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y)
    (hI : ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j)
    (hconn : G.Connected) (hsize : K.card + 2 ≤ I.card) :
    vertexConnectivity G + 3 ≤ largestInducedTreeSize G := by
  sorry

/-- **WOWII Conjecture 199 for these split graphs.** For a connected split graph with
$|I| \ge |K| + 2$, if $\mathrm{tree}(G) - 2 \le \kappa(G)$ then `G` has a Hamiltonian path.
The hypothesis never holds for such graphs, by the split-graph lemma. This is the statement of
`conjecture199` in Formal Conjectures restricted to these graphs. -/
theorem conjecture199_of_split
    {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) (h : G.Connected)
    (K I : Finset α) (hcover : ∀ v, v ∈ K ∨ v ∈ I) (hdisj : Disjoint K I)
    (hK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y) (hI : ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j)
    (hsize : K.card + 2 ≤ I.card)
    (hκ : largestInducedTreeSize G - 2 ≤ vertexConnectivity G) :
    ∃ a b : α, ∃ p : G.Walk a b, p.IsHamiltonian := by
  sorry

end Wowii199
