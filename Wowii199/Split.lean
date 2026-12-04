module

public import Wowii199.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Proof of the split-graph lemma

Let `G` be a connected split graph with clique `K` and independent set `I`, $|I| \ge |K| + 2$.
Write $e = \max(\kappa(G), 1)$ and suppose $\mathrm{tree}(G) \le e + 2$. Every vertex of `I`
has at least `e` neighbours, all in `K`. For `x ∈ K` let `D x` be its neighbours in `I`. Stars
give $|D_x| \le e + 1$ and double stars give $|D_x \setminus D_y| + |D_y \setminus D_x| \le e$.
Writing $a_i, b_i$ for the numbers of clique vertices adjacent and not adjacent to `i ∈ I`,
double counting gives $b_i \ge e$, so $a_i b_i \ge e(|K| - e)$, while
$\sum_i a_i b_i = \sum_{x, y} |D_x \setminus D_y| \le |K|(|K| - 1)e/2$. These force
$|I| \le |K| - 1$.

The two tree lemmas at the top are copied from Formal Conjectures
(`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/LargestInducedTree.lean`).
-/

public section

namespace Wowii199

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
/-- The order of any induced tree is bounded by `largestInducedTreeSize`. -/
lemma card_le_largestInducedTreeSize {G : SimpleGraph α} {s : Finset α}
    (hs : (G.induce (s : Set α)).IsTree) :
    s.card ≤ largestInducedTreeSize G := by
  unfold largestInducedTreeSize
  apply le_csSup
  · refine ⟨Fintype.card α, ?_⟩
    intro n hn
    obtain ⟨t, rfl, _⟩ := hn
    exact Finset.card_le_univ t
  · exact ⟨s, rfl, hs⟩

omit [Fintype α] in
/-- Attaching a new vertex along its unique neighbor in an induced tree gives a larger
induced tree. -/
lemma isTree_induce_insert {G : SimpleGraph α} {s : Finset α} {z a : α}
    (hT : (G.induce (s : Set α)).IsTree)
    (_hz : z ∉ s) (ha : a ∈ s) (hza : G.Adj z a)
    (huniq : ∀ ⦃b : α⦄, b ∈ s → G.Adj z b → b = a) :
    (G.induce ((insert z s : Finset α) : Set α)).IsTree := by
  classical
  constructor
  · have hsconn : (G.induce (s : Set α)).Preconnected := hT.connected.preconnected
    have hzconn : (G.induce ({z} : Set α)).Preconnected := .of_subsingleton
    have hconn := connected_induce_union (v := z) (w := a) (s := ({z} : Set α))
      (t := (s : Set α)) hzconn hsconn (by simp) (by simpa using ha) hza
    rw [Finset.coe_insert]
    simpa only [Set.singleton_union] using hconn
  · intro v c hc
    let e : G.induce ((insert z s : Finset α) : Set α) ↪g G :=
      SimpleGraph.Embedding.induce _
    let q : G.Walk (e v) (e v) := c.map e.toHom
    have hq : q.IsCycle := by
      dsimp [q]
      exact (Walk.isCycle_map_iff_of_injective e.injective).2 hc
    have hq_mem (w : α) (hw : w ∈ q.support) : w ∈ insert z s := by
      dsimp [q] at hw
      rw [Walk.support_map] at hw
      obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
      change (w' : α) ∈ insert z s
      exact w'.property
    by_cases hzq : z ∈ q.support
    · let r : G.Walk z z := q.rotate z hzq
      have hr : r.IsCycle := by
        dsimp [r]
        exact hq.rotate hzq
      have hrsnd : r.snd ∈ q.support := by
        apply (q.mem_support_rotate_iff z hzq).mp
        simpa only [r] using r.getVert_mem_support 1
      have hrpenultimate : r.penultimate ∈ q.support := by
        apply (q.mem_support_rotate_iff z hzq).mp
        simpa only [r] using r.getVert_mem_support (r.length - 1)
      have hadj_snd : G.Adj z r.snd := r.adj_snd hr.not_nil
      have hadj_penultimate : G.Adj z r.penultimate :=
        (r.adj_penultimate hr.not_nil).symm
      have hsnd : r.snd ∈ s := by
        rcases Finset.mem_insert.mp (hq_mem _ hrsnd) with heq | hmem
        · exact (hadj_snd.ne heq.symm).elim
        · exact hmem
      have hpenultimate : r.penultimate ∈ s := by
        rcases Finset.mem_insert.mp (hq_mem _ hrpenultimate) with heq | hmem
        · exact (hadj_penultimate.ne heq.symm).elim
        · exact hmem
      exact hr.snd_ne_penultimate <|
        (huniq hsnd hadj_snd).trans (huniq hpenultimate hadj_penultimate).symm
    · have hqs : ∀ w ∈ q.support, w ∈ (s : Set α) := by
        intro w hw
        rcases Finset.mem_insert.mp (hq_mem w hw) with heq | hmem
        · subst w
          exact (hzq hw).elim
        · simpa using hmem
      let qi := q.induce (s : Set α) hqs
      have hqi : qi.IsCycle := by
        apply (Walk.isCycle_map_iff_of_injective
          (f := (SimpleGraph.Embedding.induce (G := G) (s : Set α)).toHom)
          (SimpleGraph.Embedding.induce (G := G) (s : Set α)).injective).mp
        rw [show qi.map (SimpleGraph.Embedding.induce (G := G) (s : Set α)).toHom = q by
          dsimp [qi]
          exact Walk.map_induce q hqs]
        exact hq
      exact hT.isAcyclic qi hqi

namespace Internal

open Finset

variable {G : SimpleGraph α}

omit [DecidableEq α] in
/-- Removing a set whose complement induces a disconnected graph bounds the connectivity. -/
lemma vertexConnectivity_le_card (S : Finset α) (h1 : 1 < Fintype.card α)
    (h : ¬ (G.induce ((S : Set α)ᶜ)).Connected) : vertexConnectivity G ≤ S.card := by
  classical
  unfold vertexConnectivity
  rw [if_neg (by omega)]
  exact csInf_le' ⟨S, rfl, Or.inl h⟩

omit [Fintype α] in
/-- Attaching a set of pairwise non-adjacent leaves to one vertex of an induced tree. -/
lemma isTree_union_leaves {s L : Finset α} {c : α}
    (hT : (G.induce (s : Set α)).IsTree) (hdisj : Disjoint s L) (hc : c ∈ s)
    (hadj : ∀ l ∈ L, G.Adj l c) (huniq : ∀ l ∈ L, ∀ b ∈ s, G.Adj l b → b = c)
    (hind : ∀ l ∈ L, ∀ l' ∈ L, ¬ G.Adj l l') :
    (G.induce ((s ∪ L : Finset α) : Set α)).IsTree := by
  induction L using Finset.induction_on with
  | empty => rw [union_empty]; exact hT
  | insert z L hz ih =>
    have ih' := ih (hdisj.mono_right (subset_insert _ _))
      (fun l hl => hadj l (mem_insert_of_mem hl))
      (fun l hl => huniq l (mem_insert_of_mem hl))
      (fun l hl l' hl' => hind l (mem_insert_of_mem hl) l' (mem_insert_of_mem hl'))
    have hzs : z ∉ s := fun h => disjoint_left.mp hdisj h (mem_insert_self _ _)
    have heq : s ∪ insert z L = insert z (s ∪ L) := by
      ext v; simp only [mem_union, mem_insert]; tauto
    rw [heq]
    refine isTree_induce_insert ih' ?_ (mem_union_left _ hc)
      (hadj z (mem_insert_self _ _)) ?_
    · simp [hzs, hz]
    · intro b hb hzb
      rcases mem_union.mp hb with hb | hb
      · exact huniq z (mem_insert_self _ _) b hb hzb
      · exact absurd hzb (hind z (mem_insert_self _ _) b (mem_insert_of_mem hb))

omit [Fintype α] [DecidableEq α] in
lemma isTree_singleton (x : α) : (G.induce (({x} : Finset α) : Set α)).IsTree := by
  rw [coe_singleton]
  let : Nonempty ↥({x} : Set α) := ⟨⟨x, by simp⟩⟩
  let : Subsingleton ↥({x} : Set α) := ⟨fun a b => by
    apply Subtype.ext
    have ha : (a : α) = x := Set.mem_singleton_iff.mp a.property
    have hb : (b : α) = x := Set.mem_singleton_iff.mp b.property
    exact ha.trans hb.symm⟩
  exact IsTree.of_subsingleton

/-- **Split-graph lemma for WOWII Conjecture 199.** In a connected split graph whose
independent side has at least two more vertices than its clique side, the largest induced
tree has at least `κ(G) + 3` vertices. -/
lemma vertexConnectivity_add_three_le_largestInducedTreeSize (K I : Finset α)
    (hcover : ∀ v, v ∈ K ∨ v ∈ I) (hdisj : Disjoint K I)
    (hK : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y)
    (hI : ∀ i ∈ I, ∀ j ∈ I, ¬ G.Adj i j)
    (hconn : G.Connected) (hsize : K.card + 2 ≤ I.card) :
    vertexConnectivity G + 3 ≤ largestInducedTreeSize G := by
  classical
  by_contra hlt
  push Not at hlt
  set d := vertexConnectivity G with hd
  set t := largestInducedTreeSize G with htdef
  set e := max d 1 with he
  have he1 : 1 ≤ e := le_max_right _ _
  have hde : d ≤ e := le_max_left _ _
  have ht : t ≤ e + 2 := by omega
  set k := K.card with hk
  set m := I.card with hm
  set D : α → Finset α := fun x => I.filter (fun i => G.Adj x i) with hD
  set a : α → ℕ := fun i => (K.filter (fun x => G.Adj x i)).card with ha
  set b : α → ℕ := fun i => (K.filter (fun x => ¬ G.Adj x i)).card with hb
  have hIK : ∀ v ∈ I, v ∉ K := fun v hv hvK => disjoint_left.mp hdisj hvK hv
  have hKI' : ∀ v ∈ K, v ∉ I := fun v hv hvI => disjoint_left.mp hdisj hv hvI
  have hnbK : ∀ i ∈ I, ∀ w, G.Adj i w → w ∈ K := by
    intro i hi w hw
    rcases hcover w with h | h
    · exact h
    · exact absurd hw (hI i hi w h)
  have hcard : 1 < Fintype.card α := by
    have : I.card ≤ Fintype.card α := card_le_univ I
    omega
  have hDsub : ∀ x, D x ⊆ I := fun x => filter_subset _ _
  -- (F1) every independent vertex has at least `e` neighbours
  have hF1 : ∀ i ∈ I, e ≤ a i := by
    intro i hi
    obtain ⟨j, hj, hji⟩ : ∃ j ∈ I, j ≠ i := by
      by_contra h
      push Not at h
      have : I ⊆ {i} := fun j hj => mem_singleton.mpr (h j hj)
      have := card_le_card this
      simp at this
      omega
    have h1 : 1 ≤ a i := by
      obtain ⟨p⟩ := hconn.preconnected i j
      have hnil : ¬ p.Nil := Walk.not_nil_of_ne hji.symm
      have hadj := p.adj_snd hnil
      exact card_pos.mpr ⟨_, mem_filter.mpr ⟨hnbK i hi _ hadj, hadj.symm⟩⟩
    have h2 : d ≤ a i := by
      apply vertexConnectivity_le_card _ hcard
      intro hc
      have hiS : i ∈ ((K.filter (fun x => G.Adj x i) : Finset α) : Set α)ᶜ := by
        simp [hIK i hi]
      have hjS : j ∈ ((K.filter (fun x => G.Adj x i) : Finset α) : Set α)ᶜ := by
        simp [hIK j hj]
      obtain ⟨p⟩ := hc.preconnected ⟨i, hiS⟩ ⟨j, hjS⟩
      have hne : (⟨i, hiS⟩ : ↥(((K.filter (fun x => G.Adj x i) : Finset α) : Set α)ᶜ)) ≠ ⟨j, hjS⟩ := by
        intro h; exact hji (congrArg Subtype.val h).symm
      have hadj := p.adj_snd (Walk.not_nil_of_ne hne)
      have hw := p.snd.2
      have hG : G.Adj i p.snd.1 := hadj
      simp [hnbK i hi _ hG, hG.symm] at hw
    omega
  -- (F2) stars: |D x| + 1 ≤ t
  have hF2 : ∀ x ∈ K, (D x).card + 1 ≤ t := by
    intro x hx
    have hdj : Disjoint ({x} : Finset α) (D x) := by
      rw [disjoint_singleton_left]
      intro h; exact hKI' x hx (hDsub x h)
    have hT := isTree_union_leaves (G := G) (s := {x}) (L := D x) (c := x) (isTree_singleton x)
      hdj (mem_singleton_self x)
      (fun l hl => (mem_filter.mp hl).2.symm)
      (fun l _ b hb _ => mem_singleton.mp hb)
      (fun l hl l' hl' => hI l (hDsub x hl) l' (hDsub x hl'))
    have := card_le_largestInducedTreeSize hT
    rw [card_union_of_disjoint hdj, card_singleton] at this
    omega
  -- (F3) double stars: |D x \ D y| + |D y \ D x| + 2 ≤ t
  have hF3 : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → (D x \ D y).card + (D y \ D x).card + 2 ≤ t := by
    intro x hx y hy hxy
    have hxyadj := hK x hx y hy hxy
    have hT0 : (G.induce (((insert y {x} : Finset α)) : Set α)).IsTree := by
      refine isTree_induce_insert (isTree_singleton x) ?_ (mem_singleton_self x)
        hxyadj.symm ?_
      · simpa using hxy.symm
      · intro b hb _; exact mem_singleton.mp hb
    have hdj1 : Disjoint (insert y {x} : Finset α) (D x \ D y) := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      have hvI := hDsub x (mem_sdiff.mp hv').1
      rcases mem_insert.mp hv with rfl | hv
      · exact hKI' _ hy hvI
      · rw [mem_singleton.mp hv] at hvI; exact hKI' _ hx hvI
    have hT1 := isTree_union_leaves (G := G) (c := x) hT0 hdj1 (by simp)
      (fun l hl => (mem_filter.mp (mem_sdiff.mp hl).1).2.symm)
      (by
        intro l hl b hb hlb
        rcases mem_insert.mp hb with rfl | hb
        · exact absurd (mem_filter.mpr ⟨hDsub x (mem_sdiff.mp hl).1, hlb.symm⟩) (mem_sdiff.mp hl).2
        · exact mem_singleton.mp hb)
      (fun l hl l' hl' => hI l (hDsub x (mem_sdiff.mp hl).1) l' (hDsub x (mem_sdiff.mp hl').1))
    have hdj2 : Disjoint (insert y {x} ∪ (D x \ D y)) (D y \ D x) := by
      rw [Finset.disjoint_left]
      intro v hv hv'
      have hvI := hDsub y (mem_sdiff.mp hv').1
      rcases mem_union.mp hv with hv | hv
      · rcases mem_insert.mp hv with rfl | hv
        · exact hKI' _ hy hvI
        · rw [mem_singleton.mp hv] at hvI; exact hKI' _ hx hvI
      · exact (mem_sdiff.mp hv').2 (mem_sdiff.mp hv).1
    have hT2 := isTree_union_leaves (G := G) (c := y) hT1 hdj2 (by simp)
      (fun l hl => (mem_filter.mp (mem_sdiff.mp hl).1).2.symm)
      (by
        intro l hl b hb hlb
        rcases mem_union.mp hb with hb | hb
        · rcases mem_insert.mp hb with rfl | hb
          · rfl
          · rw [mem_singleton.mp hb] at hlb
            exact absurd (mem_filter.mpr ⟨hDsub y (mem_sdiff.mp hl).1, hlb.symm⟩) (mem_sdiff.mp hl).2
        · exact absurd hlb (hI l (hDsub y (mem_sdiff.mp hl).1) b (hDsub x (mem_sdiff.mp hb).1)))
      (fun l hl l' hl' => hI l (hDsub y (mem_sdiff.mp hl).1) l' (hDsub y (mem_sdiff.mp hl').1))
    have := card_le_largestInducedTreeSize hT2
    rw [card_union_of_disjoint hdj2, card_union_of_disjoint hdj1,
      card_insert_of_notMem (by simpa using hxy.symm), card_singleton] at this
    omega
  -- (F4) double counting the edges between `K` and `I`
  have hF4 : ∑ i ∈ I, a i = ∑ x ∈ K, (D x).card := by
    simp only [ha, hD, card_filter]
    exact sum_comm
  have hab : ∀ i, a i + b i = k := fun i => card_filter_add_card_filter_not _
  -- (F5) ∑ a_i b_i = ∑_x ∑_y |D x \ D y|
  have hF5 : ∑ i ∈ I, a i * b i = ∑ x ∈ K, ∑ y ∈ K, (D x \ D y).card := by
    have hsd : ∀ x y, (D x \ D y).card =
        ∑ i ∈ I, (if G.Adj x i then 1 else 0) * (if ¬ G.Adj y i then 1 else 0) := by
      intro x y
      have : D x \ D y = I.filter (fun i => G.Adj x i ∧ ¬ G.Adj y i) := by
        ext v; simp only [hD, mem_sdiff, mem_filter]; tauto
      rw [this, card_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases h1 : G.Adj x i <;> by_cases h2 : G.Adj y i <;> simp [h1, h2]
    have hab' : ∀ i, a i * b i = ∑ x ∈ K, ∑ y ∈ K,
        (if G.Adj x i then 1 else 0) * (if ¬ G.Adj y i then 1 else 0) := by
      intro i
      simp only [ha, hb, card_filter, sum_mul_sum]
    simp_rw [hsd]
    rw [sum_congr rfl fun i _ => hab' i]
    conv_lhs => rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    exact sum_comm
  -- (F6) for each `x`, the double-star bound summed over `y`
  have hF6 : ∀ x ∈ K, ∑ y ∈ K, ((D x \ D y).card + (D y \ D x).card) ≤ (k - 1) * e := by
    intro x hx
    rw [← add_sum_erase K _ hx]
    simp only [sdiff_self, bot_eq_empty, card_empty, add_zero, zero_add]
    calc ∑ y ∈ K.erase x, ((D x \ D y).card + (D y \ D x).card) ≤ ∑ y ∈ K.erase x, e :=
          sum_le_sum fun y hy => by
            have := hF3 x hx y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm
            omega
      _ = (k - 1) * e := by rw [sum_const, card_erase_of_mem hx, smul_eq_mul]
  set S := ∑ x ∈ K, ∑ y ∈ K, (D x \ D y).card with hSdef
  have hS2 : 2 * S ≤ k * ((k - 1) * e) := by
    have hsym : ∑ x ∈ K, ∑ y ∈ K, (D y \ D x).card = S := sum_comm
    have h1 : ∑ x ∈ K, ∑ y ∈ K, ((D x \ D y).card + (D y \ D x).card) = 2 * S := by
      simp only [sum_add_distrib, hsym]
      rw [← hSdef]
      omega
    calc 2 * S = _ := h1.symm
      _ ≤ ∑ x ∈ K, (k - 1) * e := sum_le_sum hF6
      _ = k * ((k - 1) * e) := by rw [sum_const, smul_eq_mul]
  -- (F7) total degree from the clique side
  have hsumA : ∑ i ∈ I, a i ≤ k * (e + 1) := by
    rw [hF4]
    calc ∑ x ∈ K, (D x).card ≤ ∑ x ∈ K, (e + 1) :=
          sum_le_sum fun x hx => by have := hF2 x hx; omega
      _ = k * (e + 1) := by rw [sum_const, smul_eq_mul]
  have hsumA' : m * e ≤ ∑ i ∈ I, a i := by
    calc m * e = ∑ i ∈ I, e := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum hF1
  have h2e : 2 * e ≤ k := by nlinarith
  -- (F8) every independent vertex misses at least `e` clique vertices
  have hF8 : ∀ i ∈ I, e ≤ b i := by
    intro i hi
    have h1 : a i + (m - 1) * e ≤ ∑ j ∈ I, a j := by
      rw [← add_sum_erase I a hi]
      have : (m - 1) * e ≤ ∑ j ∈ I.erase i, a j := by
        calc (m - 1) * e = ∑ j ∈ I.erase i, e := by
              rw [sum_const, card_erase_of_mem hi, smul_eq_mul]
          _ ≤ _ := sum_le_sum fun j hj => hF1 j (mem_of_mem_erase hj)
      omega
    have := hab i
    have hm1 : (k + 1) * e ≤ (m - 1) * e := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  -- (F9) per-vertex lower bound
  have hF9 : ∀ i ∈ I, e * k ≤ a i * b i + e * e := by
    intro i hi
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (hF1 i hi)
    obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (hF8 i hi)
    have hk' : k = 2 * e + u + w := by have := hab i; omega
    rw [hk', hu, hw]
    nlinarith [Nat.zero_le (u * w)]
  have hlow : m * (e * k) ≤ S + m * (e * e) := by
    have := sum_le_sum hF9
    rw [sum_const, smul_eq_mul, sum_add_distrib, sum_const, smul_eq_mul, hF5] at this
    exact this
  -- conclude
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hkk : k - 1 = k' := by omega
  rw [hkk] at hS2
  have h2 : e * (2 * m * k) ≤ e * (k * k' + 2 * m * e) := by nlinarith
  have h3 : 2 * m * k ≤ k * k' + 2 * m * e := Nat.le_of_mul_le_mul_left h2 (by omega)
  have h4 : 2 * m * e ≤ m * k := by nlinarith
  nlinarith [Nat.mul_le_mul_right k (show k' + 3 ≤ m by omega)]



end Internal

end Wowii199
