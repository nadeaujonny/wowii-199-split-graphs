module

public import Wowii199

/-!
# Proved solution

Proofs of the statements in `Challenge.lean`, using `Wowii199.Split`.
-/

public section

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
  exact Internal.vertexConnectivity_add_three_le_largestInducedTreeSize K I hcover hdisj hK hI
    hconn hsize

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
  have := Internal.vertexConnectivity_add_three_le_largestInducedTreeSize (G := G) K I hcover
    hdisj hK hI h hsize
  omega

end Wowii199
