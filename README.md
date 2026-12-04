# WOWII Conjecture 199 on split graphs

A Lean 4 + Mathlib proof of a special case of an open graph conjecture.

**Conjecture 199** of *Written on the Wall II* (E. DeLaViña, Graffiti.pc) says: if G is a
connected graph on more than one vertex with tree(G) − 2 ≤ κ(G), then G has a Hamiltonian
path. Here tree(G) is the number of vertices of a largest induced tree and κ(G) is the vertex
connectivity. The conjecture is open. Its Lean statement is in
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/WrittenOnTheWallII/GraphConjecture199.lean).

**Result.** Let G be a connected split graph: its vertices split into a clique K and an
independent set I. If |I| ≥ |K| + 2, then tree(G) ≥ κ(G) + 3. Such graphs have no Hamiltonian
path, so they never satisfy the hypothesis, and the conjecture holds for them.

## Files

- `Challenge.lean`: the definitions (copied verbatim from Formal Conjectures) and the two
  statements: `Wowii199.vertexConnectivity_add_three_le_largestInducedTreeSize` and
  `Wowii199.conjecture199_of_split`.
- `Solution.lean`: the same statements, proved.
- `Wowii199/Defs.lean`, `Wowii199/Split.lean`: the proof.
- `comparator.json`, `formalization.yaml`: Palomar metadata.

No `sorry`; the proofs use only `propext`, `Classical.choice` and `Quot.sound`.

## Proof idea

Write e = max(κ(G), 1) and suppose tree(G) ≤ e + 2. Every vertex of I has at least e
neighbours, all in K. For x in K let D_x be its neighbours in I. A star at x gives
|D_x| ≤ e + 1. A double star on an edge xy of K gives |D_x \ D_y| + |D_y \ D_x| ≤ e. For i in I,
let a_i and b_i count the clique vertices adjacent and not adjacent to i. Double counting gives
b_i ≥ e, so a_i·b_i ≥ e(|K| − e). Summing over pairs, Σ a_i·b_i = Σ_{x,y} |D_x \ D_y| ≤
|K|(|K| − 1)e/2. Together these force |I| ≤ |K| − 1, a contradiction.

A longer write-up with brute-force checks is in
[wowii-search](https://github.com/nadeaujonny/wowii-search/tree/main/conjectures-189-199).

## Building

```text
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Submitted to the Palomar registry through https://submit.palomar-registry.org/.

The proof was written with Claude (Anthropic), directed by Jonathan Nadeau. Built from the
[Palomar template](https://github.com/PalomarRegistry/PalomarTemplate) (Apache-2.0).
