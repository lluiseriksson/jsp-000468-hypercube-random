import HypercubeRandom.HypercubeIso
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Perm

open scoped BigOperators Classical Finset
open Finset SimpleGraph

namespace HypercubeRandom

noncomputable section

/-!
# Overlap Subgraph Components, Closed-Walk Encoding, and Permutation Counting

For any permutation `π : Equiv.Perm (Fin d → Bool)`, let `overlapEdges d π` be the
set of edges of `Q_d` whose image under `π` is also an edge of `Q_d`.

We prove:
1. Any nonempty finite connected component `C` of a simple graph `G` admits a closed
   walk of length `2 * (C.card - 1)` starting at any `r ∈ C` that visits every vertex
   of `C` (proved in ~25 lines via list-detour insertion, zero tree acyclicity needed).
2. Component-wise hypercube isoperimetric bound on `|F|` for any edge set `F ⊆ E(Q_d)`
   with `v` active vertices and `c` active connected components:
   `2 * |F| ≤ (v - 2c + 2) log₂ (v - 2c + 2) + 2(c - 1)`.
3. Exact injective closed-walk encoding bounding the number of permutations `π` with
   `v(π) = v` active vertices and `c(π) = c` components:
   `#{π | v(π) = v ∧ c(π) = c} ≤ (n.choose c) * 2^v * d^(2*(v-c)) * n^c * d^(v-c) * (n - v)!`.
4. Exact matching and non-matching `M ⊔ R` subgraph counting bounds for small `v < d^4`.
-/

abbrev QVert (d : ℕ) := Fin d → Bool

/-- Set of edges of `Q_d` whose image under `π` is also an edge of `Q_d`. -/
def overlapEdges (d : ℕ) (π : Equiv.Perm (QVert d)) : Finset (Sym2 (QVert d)) :=
  (hypercube d).edgeFinset.filter fun e => e.map π ∈ (hypercube d).edgeFinset

/-- Active (non-isolated) vertices incident to at least one edge of `F`. -/
def activeVerts {V : Type*} [Fintype V] [DecidableEq V] (F : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter fun v => ∃ e ∈ F, v ∈ e

/-- Simple graph on `V` whose edges are the non-diagonal elements of `F`. -/
def graphOf {V : Type*} (F : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (F : Set (Sym2 V))

lemma graphOf_adj_iff {V : Type*} {F : Finset (Sym2 V)} {u v : V} :
    (graphOf F).Adj u v ↔ s(u, v) ∈ F ∧ u ≠ v := by
  simp [graphOf, SimpleGraph.fromEdgeSet_adj]

/-- For `F ⊆ (hypercube d).edgeFinset`, every edge in `F` is non-diagonal, so
`graphOf F` has exact edge finset `F` and is a subgraph of `hypercube d`. -/
lemma graphOf_le_hypercube {d : ℕ} {F : Finset (Sym2 (QVert d))}
    (hF : F ⊆ (hypercube d).edgeFinset) : graphOf F ≤ hypercube d := by
  intro u v huv
  rw [graphOf_adj_iff] at huv
  have hmem : s(u, v) ∈ (hypercube d).edgeFinset := hF huv.1
  rwa [mem_edgeFinset] at hmem

lemma activeVerts_mem_iff {d : ℕ} {F : Finset (Sym2 (QVert d))}
    (hF : F ⊆ (hypercube d).edgeFinset) {v : QVert d} :
    v ∈ activeVerts F ↔ ∃ w : QVert d, (graphOf F).Adj v w := by
  simp only [activeVerts, Finset.mem_filter, Finset.mem_univ, true_and, graphOf_adj_iff]
  constructor
  · rintro ⟨e, he, hve⟩
    have hadj_q : e ∈ (hypercube d).edgeSet := (mem_edgeFinset.mp (hF he))
    rcases e with ⟨a, b⟩
    have hne : a ≠ b := (hypercube d).ne_of_adj hadj_q
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact ⟨b, he, hne⟩
    · exact ⟨a, by rwa [Sym2.eq_swap], hne.symm⟩
  · rintro ⟨w, he, _⟩
    exact ⟨s(v, w), he, Sym2.mem_mk_left v w⟩

/-- Connected component of `v` in `graphOf F`, as a `Finset`. -/
def compOf {V : Type*} [Fintype V] [DecidableEq V] (F : Finset (Sym2 V)) (v : V) : Finset V :=
  Finset.univ.filter fun w => (graphOf F).Reachable v w

/-- Set of connected components of `graphOf F` lying inside `activeVerts F`. -/
def activeComps {V : Type*} [Fintype V] [DecidableEq V] (F : Finset (Sym2 V)) : Finset (Finset V) :=
  (activeVerts F).image (compOf F)

lemma mem_compOf_self {V : Type*} [Fintype V] [DecidableEq V] (F : Finset (Sym2 V)) (v : V) :
    v ∈ compOf F v := by
  simp [compOf]

lemma compOf_eq_of_mem {V : Type*} [Fintype V] [DecidableEq V] {F : Finset (Sym2 V)} {u v : V}
    (h : v ∈ compOf F u) : compOf F v = compOf F u := by
  rw [compOf, Finset.mem_filter] at h
  ext w
  simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hw => h.2.trans hw, fun hw => h.2.symm.trans hw⟩

lemma compOf_disjoint_or_eq {V : Type*} [Fintype V] [DecidableEq V] (F : Finset (Sym2 V)) (u v : V) :
    compOf F u = compOf F v ∨ Disjoint (compOf F u) (compOf F v) := by
  by_cases h : (graphOf F).Reachable u v
  · left; exact (compOf_eq_of_mem (by simp [compOf, h])).symm
  · right
    rw [Finset.disjoint_left]
    intro w hwu hwv
    rw [compOf, Finset.mem_filter] at hwu hwv
    exact h (hwu.2.trans hwv.2.symm)

lemma activeComps_pairwiseDisjoint {V : Type*} [Fintype V] [DecidableEq V] (F : Finset (Sym2 V)) :
    (activeComps F : Set (Finset V)).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  rcases Finset.mem_image.mp hC₁ with ⟨u, _, rfl⟩
  rcases Finset.mem_image.mp hC₂ with ⟨v, _, rfl⟩
  rcases compOf_disjoint_or_eq F u v with heq | hdisj
  · exact absurd heq hne
  · exact hdisj

lemma activeComps_biUnion_eq {d : ℕ} {F : Finset (Sym2 (QVert d))}
    (hF : F ⊆ (hypercube d).edgeFinset) :
    (activeComps F).biUnion id = activeVerts F := by
  ext v
  simp only [Finset.mem_biUnion, id_eq, activeComps, Finset.mem_image]
  constructor
  · rintro ⟨C, ⟨u, hu, rfl⟩, hvC⟩
    rw [compOf, Finset.mem_filter] at hvC
    rcases (activeVerts_mem_iff hF).mp hu with ⟨w, huw⟩
    by_cases huv : u = v
    · rwa [← huv]
    · -- Reachable u v with u ≠ v implies v has an incident edge in graphOf F
      rcases hvC.2 with ⟨p⟩
      have hlast : ∃ x : QVert d, (graphOf F).Adj v x := by
        match p.reverse with
        | .nil => exact absurd rfl huv
        | .cons hadj _ => exact ⟨_, hadj⟩
      exact (activeVerts_mem_iff hF).mpr hlast
  · intro hv
    exact ⟨compOf F v, ⟨v, hv, rfl⟩, mem_compOf_self F v⟩

lemma sum_card_activeComps {d : ℕ} {F : Finset (Sym2 (QVert d))}
    (hF : F ⊆ (hypercube d).edgeFinset) :
    ∑ C ∈ activeComps F, C.card = (activeVerts F).card := by
  simpa [Finset.card_biUnion (activeComps_pairwiseDisjoint F)] using
    congrArg Finset.card (activeComps_biUnion_eq hF)

lemma two_le_card_of_mem_activeComps {d : ℕ} {F : Finset (Sym2 (QVert d))}
    (hF : F ⊆ (hypercube d).edgeFinset) {C : Finset (QVert d)} (hC : C ∈ activeComps F) :
    2 ≤ C.card := by
  rcases Finset.mem_image.mp hC with ⟨u, hu, rfl⟩
  rcases (activeVerts_mem_iff hF).mp hu with ⟨w, huw⟩
  have hne : u ≠ w := (graphOf F).ne_of_adj huw
  have hu_mem : u ∈ compOf F u := mem_compOf_self F u
  have hw_mem : w ∈ compOf F u := by
    simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
    exact huw.reachable
  have hsub : ({u, w} : Finset (QVert d)) ⊆ compOf F u := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hu_mem
    · rw [Finset.mem_singleton.mp hx']; exact hw_mem
  calc 2 = ({u, w} : Finset (QVert d)).card := (Finset.card_pair hne).symm
    _ ≤ (compOf F u).card := Finset.card_le_card hsub

/-- Component-wise hypercube edge-isoperimetric bound:
for any nonempty `F ⊆ E(Q_d)` with `v = |activeVerts F|` and `c = |activeComps F|`,
`2 * |F| ≤ (v - 2c + 2) log₂ (v - 2c + 2) + 2(c - 1)`. -/
theorem card_edges_le_component_iso {d : ℕ} {F : Finset (Sym2 (QVert d))}
    (hF : F ⊆ (hypercube d).edgeFinset) (hFne : F.Nonempty) :
    2 * (F.card : ℝ) ≤
      (((activeVerts F).card - 2 * (activeComps F).card + 2 : ℕ) : ℝ) *
        Real.logb 2 (((activeVerts F).card - 2 * (activeComps F).card + 2 : ℕ) : ℝ) +
      2 * (((activeComps F).card - 1 : ℕ) : ℝ) := by
  have hAne : (activeVerts F).Nonempty := by
    rcases hFne with ⟨e, he⟩
    rcases e with ⟨u, v⟩
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, s(u, v), he, Sym2.mem_mk_left u v⟩⟩
  have hCne : (activeComps F).Nonempty := hAne.image _
  -- Every edge of F lies inside a unique component C ∈ activeComps F
  have hF_sub : F ⊆ (activeComps F).biUnion fun C =>
      (hypercube d).edgeFinset.filter fun e => ∀ v ∈ e, v ∈ C := by
    intro e he
    have hadj_q : e ∈ (hypercube d).edgeFinset := hF he
    rcases e with ⟨u, v⟩
    have hne : u ≠ v := (hypercube d).ne_of_adj (mem_edgeFinset.mp hadj_q)
    have hu : u ∈ activeVerts F :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, s(u, v), he, Sym2.mem_mk_left u v⟩
    rw [Finset.mem_biUnion]
    refine ⟨compOf F u, Finset.mem_image.mpr ⟨u, hu, rfl⟩, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨hadj_q, fun w hw => ?_⟩
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact mem_compOf_self F w
    · simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (graphOf_adj_iff.mpr ⟨he, hne⟩).reachable
  have hcard_le : F.card ≤ ∑ C ∈ activeComps F, inducedEdgeCount C :=
    (Finset.card_le_card hF_sub).trans Finset.card_biUnion_le
  have hreal_le : 2 * (F.card : ℝ) ≤ ∑ C ∈ activeComps F, 2 * (inducedEdgeCount C : ℝ) := by
    rw [← Finset.mul_sum]
    have h1 : (F.card : ℝ) ≤ ∑ C ∈ activeComps F, (inducedEdgeCount C : ℝ) := by
      rw [← Nat.cast_sum]
      exact Nat.cast_le.mpr hcard_le
    linarith
  have hiso : ∑ C ∈ activeComps F, 2 * (inducedEdgeCount C : ℝ) ≤
      ∑ C ∈ activeComps F, (C.card : ℝ) * Real.logb 2 (C.card : ℝ) :=
    Finset.sum_le_sum fun C _ => hypercube_edge_isoperimetric d C
  have hconv := sum_mul_logb_le_of_two_le (activeComps F) hCne Finset.card
    (fun C hC => two_le_card_of_mem_activeComps hF hC)
  rw [sum_card_activeComps hF] at hconv
  exact hreal_le.trans (hiso.trans hconv)

section ClosedWalkCovering

/-- A closed walk on `G` represented as a list `l : List V` of length `L + 1`,
starting and ending at `r`, with every consecutive pair adjacent in `G`. -/
def IsClosedWalk {V : Type*} (G : SimpleGraph V) (r : V) (l : List V) : Prop :=
  l.head? = some r ∧ l.getLast? = some r ∧ l.IsChain G.Adj

/-- List-detour insertion: if `l` is a closed walk at `r` containing `u`, and `G.Adj u w`,
then inserting `[w, u]` right after an occurrence of `u` gives a closed walk of length
`l.length + 2` visiting `w` in addition to all vertices of `l`. -/
lemma insert_detour_walk {V : Type*} {G : SimpleGraph V} {r u w : V} {l : List V}
    (hl : IsClosedWalk G r l) (hu : u ∈ l) (huw : G.Adj u w) :
    ∃ l' : List V, IsClosedWalk G r l' ∧ l'.length = l.length + 2 ∧
      ∀ x : V, x ∈ l' ↔ x = w ∨ x ∈ l := by
  obtain ⟨hhead, hlast, hchain⟩ := hl
  obtain ⟨pref, suff, rfl⟩ := List.append_of_mem hu
  refine ⟨pref ++ (u :: w :: u :: suff), ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · cases pref with
      | nil => simpa using hhead
      | cons a t => simpa using hhead
    · cases suff with
      | nil =>
        have hlu : u = r := by simpa using hlast
        simp [hlu]
      | cons a t =>
        simpa using hlast
    · -- Prove IsChain G.Adj (pref ++ u :: w :: u :: suff)
      have h1 : (pref ++ [u]).IsChain G.Adj := by
        have : pref ++ u :: suff = (pref ++ [u]) ++ suff := by simp
        rw [this] at hchain
        exact hchain.left_of_append
      have h2 : (u :: suff).IsChain G.Adj := hchain.right_of_append
      have hmid : (u :: w :: u :: suff).IsChain G.Adj :=
        List.IsChain.cons_cons huw (List.IsChain.cons_cons huw.symm h2)
      -- Glue (pref ++ [u]) and (u :: w :: u :: suff) at shared vertex u
      have hglue : ∀ (p : List V), (p ++ [u]).IsChain G.Adj →
          (u :: w :: u :: suff).IsChain G.Adj →
          (p ++ (u :: w :: u :: suff)).IsChain G.Adj := by
        intro p hp hm
        induction p with
        | nil => exact hm
        | cons a t ih =>
          cases t with
          | nil =>
            simp only [List.cons_append, List.nil_append] at hp ⊢
            have hau : G.Adj a u := List.isChain_cons_cons.mp hp |>.1
            exact List.IsChain.cons_cons hau hm
          | cons b t' =>
            simp only [List.cons_append] at hp ⊢
            have hab : G.Adj a b := List.isChain_cons_cons.mp hp |>.1
            have htail : ((b :: t') ++ [u]).IsChain G.Adj := List.isChain_cons_cons.mp hp |>.2
            exact List.IsChain.cons_cons hab (ih htail)
      exact hglue pref h1 hmid
  · simp; omega
  · intro x
    simp only [List.mem_append, List.mem_cons]
    tauto

lemma exists_crossing_edge_of_walk {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {a b : V} (p : G.Walk a b) (ha : a ∈ S) (hb : b ∉ S) :
    ∃ u w : V, u ∈ S ∧ w ∉ S ∧ G.Adj u w := by
  induction p with
  | nil => exact absurd ha hb
  | @cons x y z hadj p' ih =>
    by_cases hy : y ∈ S
    · exact ih hy hb
    · exact ⟨x, y, ha, hy, hadj⟩

/-- **Closed-Walk Covering Lemma**: For any finite connected component `C = compOf F r`
of `graphOf F`, there exists a closed walk `l` on `graphOf F` starting and ending at `r`
of length `2 * (C.card - 1) + 1` whose vertex set is exactly `C`. -/
theorem exists_closed_walk_covering_comp {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset (Sym2 V)) (r : V) :
    ∃ l : List V, IsClosedWalk (graphOf F) r l ∧
      l.length = 2 * ((compOf F r).card - 1) + 1 ∧
      ∀ x : V, x ∈ l ↔ x ∈ compOf F r := by
  -- Inductively grow a visited set S ⊆ compOf F r of size k (1 ≤ k ≤ |compOf F r|)
  suffices h : ∀ k : ℕ, 1 ≤ k → k ≤ (compOf F r).card →
      ∃ (S : Finset V) (l : List V),
        S ⊆ compOf F r ∧ S.card = k ∧
        IsClosedWalk (graphOf F) r l ∧
        l.length = 2 * (k - 1) + 1 ∧
        ∀ x : V, x ∈ l ↔ x ∈ S by
    have hpos : 1 ≤ (compOf F r).card := Finset.card_pos.mpr ⟨r, mem_compOf_self F r⟩
    obtain ⟨S, l, hsub, hcard, hwalk, hlen, hmem⟩ := h (compOf F r).card hpos (le_refl _)
    have hEq : S = compOf F r := Finset.eq_of_subset_of_card_le hsub (by omega)
    subst hEq
    exact ⟨l, hwalk, hlen, hmem⟩
  intro k hk1 hk_le
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨{r}, [r], ?_, by simp, ⟨rfl, rfl, List.isChain_singleton r⟩, rfl, fun x => by simp⟩
      intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact mem_compOf_self F r
    · have hk_ge1 : 1 ≤ k := by omega
      obtain ⟨S, l, hsub, hcard, hwalk, hlen, hmem⟩ := ih hk_ge1 (by omega)
      -- Since |S| = k < |compOf F r|, find a vertex z ∈ compOf F r \ S
      have hssub : S ⊂ compOf F r := Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub, fun heq => by rw [heq] at hcard; omega⟩
      obtain ⟨z, hzC, hzS⟩ := Finset.exists_of_ssubset hssub
      -- Walk from r ∈ S to z ∉ S in graphOf F; find first edge crossing out of S
      have hreach : (graphOf F).Reachable r z := (Finset.mem_filter.mp hzC).2
      rcases hreach with ⟨p⟩
      have hcross : ∃ u w : V, u ∈ S ∧ w ∉ S ∧ (graphOf F).Adj u w := by
        have hrS : r ∈ S := (hmem r).mp (by
          cases l with
          | nil => simp [IsClosedWalk] at hwalk
          | cons a t =>
            have har : a = r := by simpa [IsClosedWalk] using hwalk.1
            subst har; simp)
        exact exists_crossing_edge_of_walk p hrS hzS
      obtain ⟨u, w, huS, hwS, huw⟩ := hcross
      have hwC : w ∈ compOf F r := by
        have huC : u ∈ compOf F r := hsub huS
        rw [compOf, Finset.mem_filter] at huC ⊢
        exact ⟨Finset.mem_univ w, huC.2.trans huw.reachable⟩
      obtain ⟨l', hwalk', hlen', hmem'⟩ := insert_detour_walk hwalk ((hmem u).mpr huS) huw
      refine ⟨insert w S, l', Finset.insert_subset hwC hsub, ?_, hwalk', ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hwS, hcard]
      · omega
      · intro x
        rw [hmem' x, Finset.mem_insert, hmem x]

end ClosedWalkCovering

section WalkEncoding

/-- Follow a list of bit-flip coordinates in `Q_d` starting from `r`. -/
def traceWalk {d : ℕ} (r : QVert d) : List (Fin d) → List (QVert d)
  | [] => [r]
  | i :: is => r :: traceWalk (flipBit r i) is

lemma traceWalk_length {d : ℕ} (r : QVert d) (cs : List (Fin d)) :
    (traceWalk r cs).length = cs.length + 1 := by
  induction cs generalizing r with
  | nil => rfl
  | cons i is ih => simp [traceWalk, ih]

/-- Every walk on `Q_d` is uniquely determined by its starting vertex and flip sequence. -/
lemma exists_coords_of_walk {d : ℕ} {r : QVert d} {l : List (QVert d)}
    (hhead : l.head? = some r) (hchain : l.IsChain (hypercube d).Adj) :
    ∃ cs : List (Fin d), cs.length + 1 = l.length ∧ traceWalk r cs = l := by
  induction l generalizing r with
  | nil => simp at hhead
  | cons a t ih =>
    have har : a = r := by simpa using hhead
    subst har
    cases t with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons b t' =>
      have hadj : (hypercube d).Adj a b := (List.isChain_cons_cons.mp hchain).1
      have htail : (b :: t').IsChain (hypercube d).Adj := (List.isChain_cons_cons.mp hchain).2
      obtain ⟨i, rfl⟩ := hypercube_adj_iff_flipBit.mp hadj
      obtain ⟨cs, hlen, htr⟩ := ih rfl htail
      refine ⟨i :: cs, ?_, ?_⟩
      · simp only [List.length_cons] at hlen ⊢; omega
      · simp [traceWalk, htr]

/-- Reconstruct the values of `π` along a walk `l` on `Q_d` from its values on `seen`
and the list of image bit-flips `bs` at each first visit of an unseen vertex. -/
noncomputable def reconstructMap {d : ℕ} :
    List (QVert d) → Finset (QVert d) → (QVert d → QVert d) → List (Fin d) → (QVert d → QVert d)
  | [], _, f, _ => f
  | [_], _, f, _ => f
  | u :: v :: rest, seen, f, bs =>
    if v ∈ seen then
      reconstructMap (v :: rest) seen f bs
    else
      match bs with
      | [] => f
      | b :: bs' =>
        reconstructMap (v :: rest) (insert v seen) (Function.update f v (flipBit (f u) b)) bs'

/-- Extract the exact list of first-visit image bit-flip coordinates along a walk `l` for `π`. -/
noncomputable def extractFlips {d : ℕ} (hd : 1 ≤ d) (π : Equiv.Perm (QVert d)) :
    List (QVert d) → Finset (QVert d) → List (Fin d)
  | [], _ => []
  | [_], _ => []
  | u :: v :: rest, seen =>
    if v ∈ seen then
      extractFlips hd π (v :: rest) seen
    else
      let b : Fin d :=
        if h : (hypercube d).Adj (π u) (π v) then (hypercube_adj_iff_flipBit.mp h).choose
        else ⟨0, hd⟩
      b :: extractFlips hd π (v :: rest) (insert v seen)

lemma extractFlips_length {d : ℕ} (hd : 1 ≤ d) (π : Equiv.Perm (QVert d))
    (l : List (QVert d)) (seen : Finset (QVert d))
    (hhead : ∀ a, l.head? = some a → a ∈ seen) :
    (extractFlips hd π l seen).length = (l.toFinset \ seen).card := by
  induction l generalizing seen with
  | nil => simp [extractFlips]
  | cons u rest ih =>
    cases rest with
    | nil =>
      have hu : u ∈ seen := hhead u rfl
      have hempty : ({u} : Finset (QVert d)) \ seen = ∅ := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.notMem_empty, iff_false,
          not_and, not_not]
        rintro rfl; exact hu
      simpa [extractFlips] using (congrArg Finset.card hempty).symm
    | cons v rest' =>
      have hu : u ∈ seen := hhead u rfl
      have hset : (u :: v :: rest').toFinset \ seen = (v :: rest').toFinset \ seen := by
        ext x
        simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_cons]
        constructor
        · rintro ⟨rfl | h, hx⟩
          · exact absurd hu hx
          · exact ⟨h, hx⟩
        · rintro ⟨h, hx⟩
          exact ⟨Or.inr h, hx⟩
      rw [hset]
      by_cases hv : v ∈ seen
      · simp only [extractFlips, hv, ↓reduceIte]
        exact ih seen (by intro a ha; cases ha; exact hv)
      · simp only [extractFlips, hv, ↓reduceIte, List.length_cons]
        rw [ih (insert v seen) (by intro a ha; cases ha; exact Finset.mem_insert_self v seen)]
        have hstep : (v :: rest').toFinset \ seen =
            insert v ((v :: rest').toFinset \ insert v seen) := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
          by_cases hxv : x = v
          · subst hxv; simp [hv]
          · simp [hxv]
        rw [hstep, Finset.card_insert_of_notMem (by simp)]

lemma reconstructMap_extractFlips {d : ℕ} (hd : 1 ≤ d) (π : Equiv.Perm (QVert d))
    (l : List (QVert d)) (seen : Finset (QVert d)) (f : QVert d → QVert d)
    (hhead : ∀ a, l.head? = some a → a ∈ seen)
    (hchain : l.IsChain (fun u v => (hypercube d).Adj (π u) (π v)))
    (hagree : ∀ x ∈ seen, f x = π x) :
    ∀ x ∈ seen ∪ l.toFinset, reconstructMap l seen f (extractFlips hd π l seen) x = π x := by
  induction l generalizing seen f with
  | nil =>
    intro x hx
    simp only [List.toFinset_nil, Finset.union_empty] at hx
    exact hagree x hx
  | cons u rest ih =>
    cases rest with
    | nil =>
      intro x hx
      have hu : u ∈ seen := hhead u rfl
      have hx' : x ∈ seen := by
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.union_insert, Finset.union_empty,
          Finset.mem_insert] at hx
        rcases hx with rfl | h
        · exact hu
        · exact h
      exact hagree x hx'
    | cons v rest' =>
      have hu : u ∈ seen := hhead u rfl
      have hadj : (hypercube d).Adj (π u) (π v) := (List.isChain_cons_cons.mp hchain).1
      have htail : (v :: rest').IsChain (fun a b => (hypercube d).Adj (π a) (π b)) :=
        (List.isChain_cons_cons.mp hchain).2
      by_cases hv : v ∈ seen
      · simp only [extractFlips, reconstructMap, hv, ↓reduceIte]
        intro x hx
        have hx' : x ∈ seen ∪ (v :: rest').toFinset := by
          simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons] at hx ⊢
          rcases hx with h | rfl | h
          · exact Or.inl h
          · exact Or.inl hu
          · exact Or.inr h
        exact ih seen f (by intro a ha; cases ha; exact hv) htail hagree x hx'
      · simp only [extractFlips, reconstructMap, hv, ↓reduceIte]
        rw [dif_pos hadj]
        have hb : flipBit (f u) (hypercube_adj_iff_flipBit.mp hadj).choose = π v := by
          rw [hagree u hu]
          exact ((hypercube_adj_iff_flipBit.mp hadj).choose_spec).symm
        have hagree' : ∀ y ∈ insert v seen,
            Function.update f v (flipBit (f u) (hypercube_adj_iff_flipBit.mp hadj).choose) y = π y := by
          intro y hy
          by_cases hyv : y = v
          · subst hyv; simp only [Function.update_self, hb]
          · simp [Function.update_of_ne hyv, hagree y (Finset.mem_of_mem_insert_of_ne hy hyv)]
        intro x hx
        have hx' : x ∈ insert v seen ∪ (v :: rest').toFinset := by
          simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hx ⊢
          rcases hx with h | rfl | h
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inr hu)
          · exact Or.inr h
        exact ih (insert v seen) _ (by intro a ha; cases ha; exact Finset.mem_insert_self v seen)
          htail hagree' x hx'

/-- Number of permutations of a finite type `V` agreeing with a fixed function `g` on a
subset `U ⊆ V` is at most `(|V| - |U|)!`. -/
lemma card_perms_agreeOn_le {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V) (g : V → V) :
    (Finset.univ.filter fun π : Equiv.Perm V => ∀ x ∈ U, π x = g x).card ≤
    (Fintype.card V - U.card).factorial := by
  let S := Finset.univ.filter fun π : Equiv.Perm V => ∀ x ∈ U, π x = g x
  change S.card ≤ (Fintype.card V - U.card).factorial
  by_cases hne : S.Nonempty
  · obtain ⟨π₀, hπ₀⟩ := hne
    have hπ₀' : ∀ x ∈ U, π₀ x = g x := (Finset.mem_filter.mp hπ₀).2
    let f : {π : Equiv.Perm V // π ∈ S} → Equiv.Perm {x : V // x ∉ U} := fun ⟨π, hπ⟩ =>
      (π₀⁻¹ * π).subtypePerm (fun x => by
        have hπ' : ∀ y ∈ U, π y = g y := (Finset.mem_filter.mp hπ).2
        constructor
        · intro hx hmem
          have h1 : (π₀⁻¹ * π) x = x := by
            simp only [Equiv.Perm.mul_apply]
            rw [hπ' x hmem, ← hπ₀' x hmem]
            exact π₀.symm_apply_apply x
          rw [h1] at hx
          exact hx hmem
        · intro hx hmem
          have h1 : (π₀⁻¹ * π) x = x := by
            have h2 : π x = π₀ ((π₀⁻¹ * π) x) := by simp
            rw [hπ₀' _ hmem] at h2
            have h3 : π ((π₀⁻¹ * π) x) = g ((π₀⁻¹ * π) x) := hπ' _ hmem
            exact (π.injective (h2.trans h3.symm)).symm
          rw [h1] at hmem
          exact hx hmem)
    have hf_inj : Function.Injective f := by
      intro ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩ heq
      apply Subtype.ext
      ext x
      by_cases hx : x ∈ U
      · rw [(Finset.mem_filter.mp hπ₁).2 x hx, (Finset.mem_filter.mp hπ₂).2 x hx]
      · have hval := congrArg (fun e : Equiv.Perm {y : V // y ∉ U} => (e ⟨x, hx⟩).1) heq
        simp only [f, Equiv.Perm.subtypePerm_apply, Equiv.Perm.mul_apply] at hval
        exact π₀⁻¹.injective hval
    have hle : Fintype.card {π : Equiv.Perm V // π ∈ S} ≤
        Fintype.card (Equiv.Perm {x : V // x ∉ U}) := Fintype.card_le_of_injective f hf_inj
    rw [Fintype.card_coe, Fintype.card_perm] at hle
    have hcard_compl : Fintype.card {x : V // x ∉ U} = Fintype.card V - U.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe]
    rw [hcard_compl] at hle
    exact hle
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Prefix sums of a list of positive natural numbers (omitting `off` and the final total). -/
def prefixSums (off : ℕ) : List ℕ → Finset ℕ
  | [] => ∅
  | [_] => ∅
  | k :: ks => insert (off + k) (prefixSums (off + k) ks)

lemma prefixSums_gt {off : ℕ} {ks : List ℕ} (hpos : ∀ k ∈ ks, 1 ≤ k) {x : ℕ}
    (hx : x ∈ prefixSums off ks) : off < x := by
  induction ks generalizing off with
  | nil => simp [prefixSums] at hx
  | cons k rest ih =>
    cases rest with
    | nil => simp [prefixSums] at hx
    | cons k' rest' =>
      simp only [prefixSums, Finset.mem_insert] at hx
      have hk : 1 ≤ k := hpos k (by simp)
      rcases hx with rfl | h
      · omega
      · have := ih (fun a ha => hpos a (by simp [ha])) h
        omega

lemma prefixSums_lt_add_sum {off : ℕ} {ks : List ℕ} (hpos : ∀ k ∈ ks, 1 ≤ k) {x : ℕ}
    (hx : x ∈ prefixSums off ks) : x < off + ks.sum := by
  induction ks generalizing off with
  | nil => simp [prefixSums] at hx
  | cons k rest ih =>
    cases rest with
    | nil => simp [prefixSums] at hx
    | cons k' rest' =>
      simp only [prefixSums, Finset.mem_insert] at hx
      have hk' : 1 ≤ k' := hpos k' (by simp)
      rcases hx with rfl | h
      · simp only [List.sum_cons]; omega
      · have hlt := ih (fun a ha => hpos a (by simp [ha])) h
        simp only [List.sum_cons] at hlt ⊢
        omega

lemma prefixSums_inj {off : ℕ} {ks₁ ks₂ : List ℕ}
    (hpos₁ : ∀ k ∈ ks₁, 1 ≤ k) (hpos₂ : ∀ k ∈ ks₂, 1 ≤ k)
    (hsum : ks₁.sum = ks₂.sum) (heq : prefixSums off ks₁ = prefixSums off ks₂) :
    ks₁ = ks₂ := by
  induction ks₁ generalizing ks₂ off with
  | nil =>
    cases ks₂ with
    | nil => rfl
    | cons b t =>
      have hb : 1 ≤ b := hpos₂ b (by simp)
      simp only [List.sum_nil, List.sum_cons] at hsum
      omega
  | cons a t₁ ih =>
    cases ks₂ with
    | nil =>
      have ha : 1 ≤ a := hpos₁ a (by simp)
      simp only [List.sum_nil, List.sum_cons] at hsum
      omega
    | cons b t₂ =>
      cases t₁ with
      | nil =>
        cases t₂ with
        | nil =>
          simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
          rw [hsum]
        | cons b' t₂' =>
          have hmem : off + b ∈ prefixSums off (b :: b' :: t₂') := by simp [prefixSums]
          rw [← heq] at hmem
          simp [prefixSums] at hmem
      | cons a' t₁' =>
        cases t₂ with
        | nil =>
          have hmem : off + a ∈ prefixSums off (a :: a' :: t₁') := by simp [prefixSums]
          rw [heq] at hmem
          simp [prefixSums] at hmem
        | cons b' t₂' =>
          have hmem_a : off + a ∈ prefixSums off (b :: b' :: t₂') := by
            rw [← heq]; simp [prefixSums]
          have hmem_b : off + b ∈ prefixSums off (a :: a' :: t₁') := by
            rw [heq]; simp [prefixSums]
          simp only [prefixSums, Finset.mem_insert] at hmem_a hmem_b
          have hab : a = b := by
            rcases hmem_a with ha_eq | ha_tail
            · omega
            · rcases hmem_b with hb_eq | hb_tail
              · omega
              · have h1 := prefixSums_gt (fun k hk => hpos₂ k (by simp [hk])) ha_tail
                have h2 := prefixSums_gt (fun k hk => hpos₁ k (by simp [hk])) hb_tail
                omega
          subst hab
          have hnot₁ : off + a ∉ prefixSums (off + a) (a' :: t₁') := fun h => by
            have := prefixSums_gt (fun k hk => hpos₁ k (by simp [hk])) h
            omega
          have hnot₂ : off + a ∉ prefixSums (off + a) (b' :: t₂') := fun h => by
            have := prefixSums_gt (fun k hk => hpos₂ k (by simp [hk])) h
            omega
          have htail_eq : prefixSums (off + a) (a' :: t₁') = prefixSums (off + a) (b' :: t₂') := by
            have h1 : (insert (off + a) (prefixSums (off + a) (a' :: t₁'))).erase (off + a) =
                (insert (off + a) (prefixSums (off + a) (b' :: t₂'))).erase (off + a) := by
              simpa [prefixSums] using congrArg (fun S => S.erase (off + a)) heq
            rwa [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] at h1
          have hsum_tail : (a' :: t₁').sum = (b' :: t₂').sum := by
            simp only [List.sum_cons] at hsum ⊢; omega
          have hrec := ih (fun k hk => hpos₁ k (by simp [hk])) (fun k hk => hpos₂ k (by simp [hk]))
            hsum_tail htail_eq
          rw [hrec]

lemma list_flatten_inj_of_lengths {α : Type*} :
    ∀ {ls₁ ls₂ : List (List α)},
      ls₁.map List.length = ls₂.map List.length →
      ls₁.flatten = ls₂.flatten →
      ls₁ = ls₂
  | [], [], _, _ => rfl
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | a :: as, b :: bs, hlen, hflat => by
    simp only [List.map_cons, List.cons.injEq] at hlen
    simp only [List.flatten_cons] at hflat
    obtain ⟨hab, hrest⟩ := List.append_inj hflat hlen.1
    rw [hab, list_flatten_inj_of_lengths hlen.2 hrest]

lemma map_eq_apply_of_mem {α β : Type*} {l₁ l₂ : List α} {f₁ f₂ : α → β}
    (hl : l₁ = l₂) (hm : l₁.map f₁ = l₂.map f₂) {x : α} (hx : x ∈ l₁) : f₁ x = f₂ x := by
  subst hl
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have h1 : (l₁.map f₁)[i]'(by simpa using hi) = (l₁.map f₂)[i]'(by simpa using hi) := by
    simp [hm]
  simpa [List.getElem_map] using h1

/-- Canonical sorting of any finset of vertices `R ⊆ QVert d` using `Fintype.equivFin`. -/
noncomputable def sortVerts {d : ℕ} (R : Finset (QVert d)) : List (QVert d) :=
  ((R.image (Fintype.equivFin (QVert d))).sort (· ≤ ·)).map (Fintype.equivFin (QVert d)).symm

lemma sortVerts_length {d : ℕ} (R : Finset (QVert d)) : (sortVerts R).length = R.card := by
  simp [sortVerts, Finset.length_sort, Finset.card_image_of_injective _ (Fintype.equivFin (QVert d)).injective]

lemma sortVerts_nodup {d : ℕ} (R : Finset (QVert d)) : (sortVerts R).Nodup := by
  unfold sortVerts
  exact (Finset.sort_nodup _ _).map (Fintype.equivFin (QVert d)).symm.injective

lemma mem_sortVerts {d : ℕ} {R : Finset (QVert d)} {x : QVert d} :
    x ∈ sortVerts R ↔ x ∈ R := by
  simp only [sortVerts, List.mem_map, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨i, ⟨y, hy, rfl⟩, h⟩
    rw [← h, Equiv.symm_apply_apply]
    exact hy
  · intro hx
    exact ⟨Fintype.equivFin (QVert d) x, ⟨x, hx, rfl⟩, by simp⟩

/-- Canonical minimum vertex of a nonempty finset `C ⊆ QVert d` under `Fintype.equivFin`. -/
noncomputable def minVert {d : ℕ} (C : Finset (QVert d)) (hC : C.Nonempty) : QVert d :=
  (Fintype.equivFin (QVert d)).symm ((C.image (Fintype.equivFin (QVert d))).min' (hC.image _))

lemma minVert_mem {d : ℕ} {C : Finset (QVert d)} (hC : C.Nonempty) : minVert C hC ∈ C := by
  have hmem := Finset.min'_mem (C.image (Fintype.equivFin (QVert d))) (hC.image _)
  rcases Finset.mem_image.mp hmem with ⟨x, hx, hxe⟩
  unfold minVert
  rw [← hxe, Equiv.symm_apply_apply]
  exact hx

/-- Canonical root finset of `activeComps F` (one representative per active component). -/
def compRoots {d : ℕ} (F : Finset (Sym2 (QVert d))) : Finset (QVert d) :=
  (activeComps F).image fun C =>
    if h : C.Nonempty then minVert C h else fun _ => false

lemma compRoots_spec {d : ℕ} {F : Finset (Sym2 (QVert d))} (hF : F ⊆ (hypercube d).edgeFinset) :
    (compRoots F).card = (activeComps F).card ∧
    (compRoots F).image (compOf F) = activeComps F ∧
    Set.InjOn (compOf F) (compRoots F : Set (QVert d)) := by
  have hne : ∀ C ∈ activeComps F, C.Nonempty := fun C hC =>
    Finset.card_pos.mp (by have := two_le_card_of_mem_activeComps hF hC; omega)
  have hmem_comp : ∀ (C : Finset (QVert d)) (hC : C ∈ activeComps F),
      compOf F (minVert C (hne C hC)) = C := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨u, _, rfl⟩
    exact compOf_eq_of_mem (minVert_mem (hne _ hC))
  have hcomp_of_root : ∀ r ∈ compRoots F, compOf F r ∈ activeComps F := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨C, hC, rfl⟩
    rw [dif_pos (hne C hC), hmem_comp C hC]
    exact hC
  have hinj_on : Set.InjOn (fun C : Finset (QVert d) =>
      if h : C.Nonempty then minVert C h else fun _ => false) (activeComps F : Set (Finset (QVert d))) := by
    intro C₁ hC₁ C₂ hC₂ heq
    simp only [Finset.mem_coe] at hC₁ hC₂
    simp only [dif_pos (hne C₁ hC₁), dif_pos (hne C₂ hC₂)] at heq
    rw [← hmem_comp C₁ hC₁, heq, hmem_comp C₂ hC₂]
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.card_image_of_injOn hinj_on
  · ext C
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact hcomp_of_root r hr
    · intro hC
      refine ⟨minVert C (hne C hC), ?_, hmem_comp C hC⟩
      rw [compRoots, Finset.mem_image]
      exact ⟨C, hC, dif_pos (hne C hC)⟩
  · intro r₁ hr₁ r₂ hr₂ heq
    rcases Finset.mem_image.mp hr₁ with ⟨C₁, hC₁, rfl⟩
    rcases Finset.mem_image.mp hr₂ with ⟨C₂, hC₂, rfl⟩
    simp only [dif_pos (hne C₁ hC₁), dif_pos (hne C₂ hC₂)] at heq ⊢
    rw [hmem_comp C₁ hC₁, hmem_comp C₂ hC₂] at heq
    subst heq
    rfl

lemma list_sum_compOf_sortVerts {d : ℕ} {F : Finset (Sym2 (QVert d))}
    (hF : F ⊆ (hypercube d).edgeFinset) :
    ((sortVerts (compRoots F)).map (fun r => (compOf F r).card)).sum = (activeVerts F).card := by
  obtain ⟨_, himg, hinj⟩ := compRoots_spec hF
  have h1 : ((sortVerts (compRoots F)).map (fun r => (compOf F r).card)).sum =
      ∑ r ∈ compRoots F, (compOf F r).card := by
    rw [← List.sum_toFinset _ (sortVerts_nodup _)]
    have htf : (sortVerts (compRoots F)).toFinset = compRoots F := by
      ext x; simp [mem_sortVerts]
    rw [htf]
  rw [h1, ← Finset.sum_image (f := Finset.card) (fun a ha b hb h => hinj ha hb h), himg]
  exact sum_card_activeComps hF

lemma list_length_le_sum {ks : List ℕ} (hpos : ∀ k ∈ ks, 1 ≤ k) :
    ks.length ≤ ks.sum := by
  induction ks with
  | nil => simp
  | cons b s ihs =>
    have hb : 1 ≤ b := hpos b (by simp)
    have hs := ihs (fun k hk => hpos k (by simp [hk]))
    simp only [List.length_cons, List.sum_cons]; omega

lemma list_sum_pred_eq {ks : List ℕ} (hpos : ∀ k ∈ ks, 1 ≤ k) :
    (ks.map (fun k => k - 1)).sum = ks.sum - ks.length := by
  induction ks with
  | nil => simp
  | cons a t ih =>
    have ha : 1 ≤ a := hpos a (by simp)
    have ht : t.length ≤ t.sum := list_length_le_sum (fun k hk => hpos k (by simp [hk]))
    have hrec := ih (fun k hk => hpos k (by simp [hk]))
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hrec ⊢
    omega

lemma list_sum_two_mul_pred_eq {ks : List ℕ} (hpos : ∀ k ∈ ks, 1 ≤ k) :
    (ks.map (fun k => 2 * (k - 1))).sum = 2 * (ks.sum - ks.length) := by
  have h1 : ∀ l : List ℕ, (l.map (fun k => 2 * (k - 1))).sum = 2 * (l.map (fun k => k - 1)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.sum_cons, ih]; ring
  rw [h1 ks, list_sum_pred_eq hpos]

/-- Helper: given any `F ⊆ E(Q_d)` and `r ∈ compRoots F`, pick a canonical covering
closed walk `coverWalk F r` and its bit-flip sequence `coverCoords F r`. -/
noncomputable def coverWalk {d : ℕ} (F : Finset (Sym2 (QVert d))) (r : QVert d) : List (QVert d) :=
  (exists_closed_walk_covering_comp F r).choose

lemma coverWalk_spec {d : ℕ} (F : Finset (Sym2 (QVert d))) (r : QVert d) :
    IsClosedWalk (graphOf F) r (coverWalk F r) ∧
    (coverWalk F r).length = 2 * ((compOf F r).card - 1) + 1 ∧
    ∀ x : QVert d, x ∈ coverWalk F r ↔ x ∈ compOf F r :=
  (exists_closed_walk_covering_comp F r).choose_spec

noncomputable def coverCoords {d : ℕ} {F : Finset (Sym2 (QVert d))}
    (hF : F ⊆ (hypercube d).edgeFinset) (r : QVert d) : List (Fin d) :=
  (exists_coords_of_walk (coverWalk_spec F r).1.1
    ((coverWalk_spec F r).1.2.2.imp fun _ _ h => graphOf_le_hypercube hF h)).choose

lemma coverCoords_spec {d : ℕ} {F : Finset (Sym2 (QVert d))}
    (hF : F ⊆ (hypercube d).edgeFinset) (r : QVert d) :
    (coverCoords hF r).length = 2 * ((compOf F r).card - 1) ∧
    traceWalk r (coverCoords hF r) = coverWalk F r := by
  have h := (exists_coords_of_walk (coverWalk_spec F r).1.1
    ((coverWalk_spec F r).1.2.2.imp fun _ _ h => graphOf_le_hypercube hF h)).choose_spec
  refine ⟨?_, h.2⟩
  have h1 : (coverCoords hF r).length + 1 = (coverWalk F r).length := h.1
  have hlen := (coverWalk_spec F r).2.1
  omega

/-- **Theorem 1 (Subgraph-Preserving Permutation Bound)**:
For ANY fixed subgraph `F ⊆ E(Q_d)` with `v = |activeVerts F|` active vertices and
`c = |activeComps F|` active components, the number of permutations `π` sending every edge
of `F` into `E(Q_d)` is at most `n^c * d^(v - c) * (n - v)!`.
This single theorem yields BOTH the matching bound `(2m)^r * (n - 2r)!` AND the
combined `M ⊔ R` bound `(2m)^r * n^{c_R} * d^{v_R - c_R} * (n - 2r - v_R)!`. -/
theorem card_perms_containing_subgraph_le (d : ℕ) (hd : 1 ≤ d)
    {F : Finset (Sym2 (QVert d))} (hF : F ⊆ (hypercube d).edgeFinset) :
    (Finset.univ.filter fun π : Equiv.Perm (QVert d) => F ⊆ overlapEdges d π).card ≤
    (Fintype.card (QVert d)) ^ (activeComps F).card *
      d ^ ((activeVerts F).card - (activeComps F).card) *
      (Fintype.card (QVert d) - (activeVerts F).card).factorial := by
  let S := Finset.univ.filter fun π : Equiv.Perm (QVert d) => F ⊆ overlapEdges d π
  let roots := sortVerts (compRoots F)
  obtain ⟨hRcard, hRimg, hRinj⟩ := compRoots_spec hF
  have hroots_len : roots.length = (activeComps F).card := by
    rw [sortVerts_length, hRcard]
  have hpos_ks : ∀ k ∈ roots.map (fun r => (compOf F r).card), 1 ≤ k := by
    intro k hk
    rcases List.mem_map.mp hk with ⟨r, _, rfl⟩
    exact Finset.card_pos.mpr ⟨r, mem_compOf_self F r⟩
  have hsum_ks : (roots.map (fun r => (compOf F r).card)).sum = (activeVerts F).card :=
    list_sum_compOf_sortVerts hF
  -- Encode each π ∈ S by (imgRoots : Fin c → QVert d, bs_vec : Fin (v - c) → Fin d)
  let c := (activeComps F).card
  let v := (activeVerts F).card
  let bsList (π : Equiv.Perm (QVert d)) : List (List (Fin d)) :=
    roots.map fun r => extractFlips hd π (coverWalk F r) {r}
  have hbs_lens : ∀ π, (bsList π).map List.length = roots.map (fun r => (compOf F r).card - 1) := by
    intro π
    simp only [bsList, List.map_map]
    refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp_apply]
    rw [extractFlips_length hd π (coverWalk F r) {r} (fun a ha => by
      have h1 := (coverWalk_spec F r).1.1
      rw [h1] at ha; cases ha; exact Finset.mem_singleton_self r)]
    have htf : (coverWalk F r).toFinset = compOf F r := by
      ext x; simp [(coverWalk_spec F r).2.2 x]
    rw [htf, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (mem_compOf_self F r)),
      Finset.card_singleton]
  have hbs_flat_len : ∀ π, (bsList π).flatten.length = v - c := by
    intro π
    rw [List.length_flatten, hbs_lens π]
    have h1 : roots.map (fun r => (compOf F r).card - 1) =
        (roots.map (fun r => (compOf F r).card)).map (fun k => k - 1) := by
      rw [List.map_map]; rfl
    rw [h1, list_sum_pred_eq hpos_ks, hsum_ks, List.length_map, hroots_len]
  let enc (π : Equiv.Perm (QVert d)) : (Fin c → QVert d) × (Fin (v - c) → Fin d) :=
    (fun j => π (roots.get (j.cast hroots_len.symm)),
     fun j => (bsList π).flatten.get (j.cast (hbs_flat_len π).symm))
  -- Any two permutations in S with the same encoding agree on all of activeVerts F!
  have hfiber_agree : ∀ π₁ ∈ S, ∀ π₂ ∈ S, enc π₁ = enc π₂ →
      ∀ x ∈ activeVerts F, π₁ x = π₂ x := by
    intro π₁ hπ₁ π₂ hπ₂ henc x hx
    have hsub₁ : F ⊆ overlapEdges d π₁ := (Finset.mem_filter.mp hπ₁).2
    have hsub₂ : F ⊆ overlapEdges d π₂ := (Finset.mem_filter.mp hπ₂).2
    -- Find root r ∈ roots such that x ∈ compOf F r
    have hCmem : compOf F x ∈ activeComps F := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    rw [← hRimg] at hCmem
    rcases Finset.mem_image.mp hCmem with ⟨r, hrR, hrC⟩
    have hr_mem : r ∈ roots := mem_sortVerts.mpr hrR
    have hroot_eq : π₁ r = π₂ r := by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr_mem
      exact congrFun (congrArg Prod.fst henc) ⟨i, by omega⟩
    have hbs_flat_eq : (bsList π₁).flatten = (bsList π₂).flatten := by
      apply List.ext_get (by rw [hbs_flat_len π₁, hbs_flat_len π₂])
      intro i hi₁ hi₂
      have h1 := congrFun (congrArg Prod.snd henc) ⟨i, by rw [← hbs_flat_len π₁]; exact hi₁⟩
      dsimp only [enc] at h1
      exact h1
    have hbs_list_eq : bsList π₁ = bsList π₂ :=
      list_flatten_inj_of_lengths (by rw [hbs_lens π₁, hbs_lens π₂]) hbs_flat_eq
    have hbs_r_eq : extractFlips hd π₁ (coverWalk F r) {r} =
        extractFlips hd π₂ (coverWalk F r) {r} :=
      map_eq_apply_of_mem rfl hbs_list_eq hr_mem
    have hchain_of : ∀ (π : Equiv.Perm (QVert d)), F ⊆ overlapEdges d π →
        (coverWalk F r).IsChain (fun a b => (hypercube d).Adj (π a) (π b)) := by
      intro π hsub
      exact (coverWalk_spec F r).1.2.2.imp fun a b hab => by
        have hmemF : s(a, b) ∈ F := (graphOf_adj_iff.mp hab).1
        have hov : s(a, b) ∈ overlapEdges d π := hsub hmemF
        have hmap : (s(a, b)).map π ∈ (hypercube d).edgeFinset := (Finset.mem_filter.mp hov).2
        simpa [Sym2.map_mk, mem_edgeFinset] using hmap
    have hx_walk : x ∈ ({r} : Finset (QVert d)) ∪ (coverWalk F r).toFinset := by
      apply Finset.mem_union_right
      rw [List.mem_toFinset, (coverWalk_spec F r).2.2, hrC]
      exact mem_compOf_self F x
    have h1 := reconstructMap_extractFlips hd π₁ (coverWalk F r) {r} (fun _ => π₁ r)
      (fun a ha => by rw [(coverWalk_spec F r).1.1] at ha; cases ha; exact Finset.mem_singleton_self r)
      (hchain_of π₁ hsub₁) (fun y hy => by rw [Finset.mem_singleton.mp hy]) x hx_walk
    have h2 := reconstructMap_extractFlips hd π₂ (coverWalk F r) {r} (fun _ => π₂ r)
      (fun a ha => by rw [(coverWalk_spec F r).1.1] at ha; cases ha; exact Finset.mem_singleton_self r)
      (hchain_of π₂ hsub₂) (fun y hy => by rw [Finset.mem_singleton.mp hy]) x hx_walk
    rw [← h1, hroot_eq, hbs_r_eq, h2]
  -- Bound S.card by summing fiber sizes over the image of enc
  have hfib_le : ∀ y ∈ S.image enc,
      (S.filter fun π => enc π = y).card ≤ (Fintype.card (QVert d) - v).factorial := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨π₀, hπ₀, rfl⟩
    calc (S.filter fun π => enc π = enc π₀).card
        ≤ (Finset.univ.filter fun π : Equiv.Perm (QVert d) =>
            ∀ x ∈ activeVerts F, π x = π₀ x).card := by
          apply Finset.card_le_card
          intro π hπ
          rw [Finset.mem_filter] at hπ ⊢
          exact ⟨Finset.mem_univ _, hfiber_agree π hπ.1 π₀ hπ₀ hπ.2⟩
      _ ≤ (Fintype.card (QVert d) - v).factorial := card_perms_agreeOn_le (activeVerts F) π₀
  calc S.card = ∑ y ∈ S.image enc, (S.filter fun π => enc π = y).card := by
        rw [Finset.card_eq_sum_card_image enc S]
    _ ≤ ∑ _y ∈ S.image enc, (Fintype.card (QVert d) - v).factorial :=
        Finset.sum_le_sum hfib_le
    _ = (S.image enc).card * (Fintype.card (QVert d) - v).factorial := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Fintype.card ((Fin c → QVert d) × (Fin (v - c) → Fin d)) *
        (Fintype.card (QVert d) - v).factorial :=
        Nat.mul_le_mul_right _ (Finset.card_le_univ _)
    _ = (Fintype.card (QVert d)) ^ c * d ^ (v - c) *
        (Fintype.card (QVert d) - v).factorial := by
        simp [Fintype.card_prod, Fintype.card_fin]

/-- **Theorem 2 (Active Vertex-Set Enumeration Bound)**:
The number of distinct active vertex sets `U = activeVerts R` arising from subgraphs
`R ⊆ E(Q_d)` with `v` active vertices and `c` active components is at most
`(n.choose c) * 2^v * d^(2*(v - c))`. -/
theorem card_activeVerts_with_vc_le (d : ℕ) (v c : ℕ) :
    ((Finset.univ.filter fun R : Finset (Sym2 (QVert d)) =>
        R ⊆ (hypercube d).edgeFinset ∧
        (activeVerts R).card = v ∧
        (activeComps R).card = c).image activeVerts).card ≤
    ((Fintype.card (QVert d)).choose c) * (2 ^ v) * (d ^ (2 * (v - c))) := by
  let subgraphs := Finset.univ.filter fun R : Finset (Sym2 (QVert d)) =>
    R ⊆ (hypercube d).edgeFinset ∧ (activeVerts R).card = v ∧ (activeComps R).card = c
  let vertsSet := subgraphs.image activeVerts
  -- For each U ∈ vertsSet, pick a witnessing R ∈ subgraphs with activeVerts R = U
  let witness (U : {X : Finset (QVert d) // X ∈ vertsSet}) : Finset (Sym2 (QVert d)) :=
    (Finset.mem_image.mp U.2).choose
  have hwit : ∀ U, witness U ∈ subgraphs ∧ activeVerts (witness U) = U.1 := fun U =>
    (Finset.mem_image.mp U.2).choose_spec
  -- Build the 3-tuple injective map into powersetCard c × powerset (range v) × (Fin (2*(v-c)) → Fin d)
  let Cod := {A : Finset (QVert d) // A ∈ (Finset.univ : Finset (QVert d)).powersetCard c} ×
      {P : Finset ℕ // P ∈ (Finset.range v).powerset} ×
      (Fin (2 * (v - c)) → Fin d)
  let enc (U : {X : Finset (QVert d) // X ∈ vertsSet}) : Cod :=
    let R := witness U
    have hRsub : R ⊆ (hypercube d).edgeFinset := (Finset.mem_filter.mp (hwit U).1).2.1
    have hRv : (activeVerts R).card = v := (Finset.mem_filter.mp (hwit U).1).2.2.1
    have hRc : (activeComps R).card = c := (Finset.mem_filter.mp (hwit U).1).2.2.2
    let roots := sortVerts (compRoots R)
    let ks := roots.map (fun r => (compOf R r).card)
    have hpos_ks : ∀ k ∈ ks, 1 ≤ k := fun k hk => by
      rcases List.mem_map.mp hk with ⟨r, _, rfl⟩
      exact Finset.card_pos.mpr ⟨r, mem_compOf_self R r⟩
    have hsum_ks : ks.sum = v := by rw [list_sum_compOf_sortVerts hRsub, hRv]
    have hlen_ks : ks.length = c := by
      rw [List.length_map, sortVerts_length, (compRoots_spec hRsub).1, hRc]
    let csList := roots.map (coverCoords hRsub)
    have hflat_len : csList.flatten.length = 2 * (v - c) := by
      rw [List.length_flatten]
      have hmap : csList.map List.length = ks.map (fun k => 2 * (k - 1)) := by
        simp only [csList, ks, List.map_map]
        refine List.map_congr_left fun r _ => (coverCoords_spec hRsub r).1
      rw [hmap, list_sum_two_mul_pred_eq hpos_ks, hsum_ks, hlen_ks]
    (⟨compRoots R, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [(compRoots_spec hRsub).1, hRc]⟩⟩,
     ⟨prefixSums 0 ks, Finset.mem_powerset.mpr fun x hx => by
        rw [Finset.mem_range]
        have := prefixSums_lt_add_sum hpos_ks hx
        omega⟩,
     fun j => csList.flatten.get (j.cast hflat_len.symm))
  have henc_inj : Function.Injective enc := by
    intro U₁ U₂ heq
    apply Subtype.ext
    have hR₁_sub : witness U₁ ⊆ (hypercube d).edgeFinset := (Finset.mem_filter.mp (hwit U₁).1).2.1
    have hR₂_sub : witness U₂ ⊆ (hypercube d).edgeFinset := (Finset.mem_filter.mp (hwit U₂).1).2.1
    have hR₁_v : (activeVerts (witness U₁)).card = v := (Finset.mem_filter.mp (hwit U₁).1).2.2.1
    have hR₂_v : (activeVerts (witness U₂)).card = v := (Finset.mem_filter.mp (hwit U₂).1).2.2.1
    have hR₁_c : (activeComps (witness U₁)).card = c := (Finset.mem_filter.mp (hwit U₁).1).2.2.2
    have hR₂_c : (activeComps (witness U₂)).card = c := (Finset.mem_filter.mp (hwit U₂).1).2.2.2
    -- 1. Equal compRoots => equal sorted roots list
    have hroots_eq : compRoots (witness U₁) = compRoots (witness U₂) := by
      exact congrArg (fun x => x.1.1) heq
    let roots := sortVerts (compRoots (witness U₁))
    have hroots_eq' : sortVerts (compRoots (witness U₂)) = roots := by
      simp [roots, hroots_eq]
    -- 2. Equal prefixSums + equal sum v => equal ks
    have hP_eq : prefixSums 0 ((sortVerts (compRoots (witness U₁))).map
        (fun r => (compOf (witness U₁) r).card)) =
      prefixSums 0 ((sortVerts (compRoots (witness U₂))).map
        (fun r => (compOf (witness U₂) r).card)) :=
      congrArg (fun x => x.2.1.1) heq
    have hpos₁ : ∀ k ∈ (sortVerts (compRoots (witness U₁))).map (fun r => (compOf (witness U₁) r).card),
        1 ≤ k := fun k hk => by
      rcases List.mem_map.mp hk with ⟨r, _, rfl⟩
      exact Finset.card_pos.mpr ⟨r, mem_compOf_self _ r⟩
    have hpos₂ : ∀ k ∈ (sortVerts (compRoots (witness U₂))).map (fun r => (compOf (witness U₂) r).card),
        1 ≤ k := fun k hk => by
      rcases List.mem_map.mp hk with ⟨r, _, rfl⟩
      exact Finset.card_pos.mpr ⟨r, mem_compOf_self _ r⟩
    have hks_eq : (sortVerts (compRoots (witness U₁))).map (fun r => (compOf (witness U₁) r).card) =
        (sortVerts (compRoots (witness U₂))).map (fun r => (compOf (witness U₂) r).card) :=
      prefixSums_inj hpos₁ hpos₂ (by
        rw [list_sum_compOf_sortVerts hR₁_sub, list_sum_compOf_sortVerts hR₂_sub, hR₁_v, hR₂_v]) hP_eq
    -- 3. Equal flattened coord list + equal chunk lengths => equal coverCoords per root
    have hlen_map₁ : ((sortVerts (compRoots (witness U₁))).map (coverCoords hR₁_sub)).map List.length =
        ((sortVerts (compRoots (witness U₁))).map (fun r => (compOf (witness U₁) r).card)).map
          (fun k => 2 * (k - 1)) := by
      simp only [List.map_map]
      exact List.map_congr_left fun r _ => (coverCoords_spec hR₁_sub r).1
    have hlen_map₂ : ((sortVerts (compRoots (witness U₂))).map (coverCoords hR₂_sub)).map List.length =
        ((sortVerts (compRoots (witness U₂))).map (fun r => (compOf (witness U₂) r).card)).map
          (fun k => 2 * (k - 1)) := by
      simp only [List.map_map]
      exact List.map_congr_left fun r _ => (coverCoords_spec hR₂_sub r).1
    have hlen_eq : ((sortVerts (compRoots (witness U₁))).map (coverCoords hR₁_sub)).map List.length =
        ((sortVerts (compRoots (witness U₂))).map (coverCoords hR₂_sub)).map List.length := by
      rw [hlen_map₁, hlen_map₂, hks_eq]
    have hflat_len₁ : ((sortVerts (compRoots (witness U₁))).map (coverCoords hR₁_sub)).flatten.length =
        2 * (v - c) := by
      rw [List.length_flatten, hlen_map₁, list_sum_two_mul_pred_eq hpos₁,
        list_sum_compOf_sortVerts hR₁_sub, hR₁_v, List.length_map, sortVerts_length,
        (compRoots_spec hR₁_sub).1, hR₁_c]
    have hflat_len₂ : ((sortVerts (compRoots (witness U₂))).map (coverCoords hR₂_sub)).flatten.length =
        2 * (v - c) := by
      rw [List.length_flatten, hlen_map₂, list_sum_two_mul_pred_eq hpos₂,
        list_sum_compOf_sortVerts hR₂_sub, hR₂_v, List.length_map, sortVerts_length,
        (compRoots_spec hR₂_sub).1, hR₂_c]
    have hflat_eq : ((sortVerts (compRoots (witness U₁))).map (coverCoords hR₁_sub)).flatten =
        ((sortVerts (compRoots (witness U₂))).map (coverCoords hR₂_sub)).flatten := by
      apply List.ext_get (by rw [hflat_len₁, hflat_len₂])
      intro i hi₁ hi₂
      have h1 := congrFun (congrArg (fun x => x.2.2) heq) ⟨i, by rw [← hflat_len₁]; exact hi₁⟩
      simpa [enc] using h1
    have hcs_eq : (sortVerts (compRoots (witness U₁))).map (coverCoords hR₁_sub) =
        (sortVerts (compRoots (witness U₂))).map (coverCoords hR₂_sub) :=
      list_flatten_inj_of_lengths hlen_eq hflat_eq
    -- 4. Equal coverCoords => equal coverWalk => equal compOf => equal activeVerts!
    have hcomp_eq : ∀ r ∈ compRoots (witness U₁),
        compOf (witness U₁) r = compOf (witness U₂) r := by
      intro r hr
      have hr_mem : r ∈ roots := mem_sortVerts.mpr hr
      have hcs_r : coverCoords hR₁_sub r = coverCoords hR₂_sub r :=
        map_eq_apply_of_mem hroots_eq'.symm hcs_eq hr_mem
      ext x
      rw [← (coverWalk_spec (witness U₁) r).2.2 x, ← (coverWalk_spec (witness U₂) r).2.2 x,
        ← (coverCoords_spec hR₁_sub r).2, ← (coverCoords_spec hR₂_sub r).2, hcs_r]
    rw [← (hwit U₁).2, ← (hwit U₂).2, ← activeComps_biUnion_eq hR₁_sub,
      ← activeComps_biUnion_eq hR₂_sub, ← (compRoots_spec hR₁_sub).2.1,
      ← (compRoots_spec hR₂_sub).2.1]
    ext x
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_image]
    constructor
    · rintro ⟨C, ⟨r, hr, rfl⟩, hxC⟩
      refine ⟨compOf (witness U₂) r, ⟨r, hroots_eq ▸ hr, rfl⟩, ?_⟩
      rwa [← hcomp_eq r hr]
    · rintro ⟨C, ⟨r, hr, rfl⟩, hxC⟩
      have hr₁ : r ∈ compRoots (witness U₁) := hroots_eq.symm ▸ hr
      refine ⟨compOf (witness U₁) r, ⟨r, hr₁, rfl⟩, ?_⟩
      rwa [hcomp_eq r hr₁]
  have hle := Fintype.card_le_of_injective enc henc_inj
  rw [Fintype.card_coe] at hle
  calc vertsSet.card ≤ Fintype.card Cod := hle
    _ = ((Fintype.card (QVert d)).choose c) * (2 ^ v) * (d ^ (2 * (v - c))) := by
        simp [Cod, Fintype.card_prod, Fintype.card_coe,
          Finset.card_powerset, Finset.card_range, Fintype.card_fin, mul_assoc]

/-- **Theorem 3 (Tail Permutation Counting Bound for `v ≥ d^4`)**:
For any `1 ≤ d` and `v, c : ℕ`, the number of permutations `π` whose overlap subgraph
`overlapEdges d π` has exactly `v` active vertices and `c` active components is at most
`(n.choose c) * 2^v * d^(2*(v - c)) * n^c * d^(v - c) * (n - v)!`. -/
theorem card_perms_with_vc_le (d : ℕ) (hd : 1 ≤ d) (v c : ℕ) :
    (Finset.univ.filter fun π : Equiv.Perm (QVert d) =>
      (activeVerts (overlapEdges d π)).card = v ∧
      (activeComps (overlapEdges d π)).card = c).card ≤
    ((Fintype.card (QVert d)).choose c) *
      (2 ^ v) * (d ^ (2 * (v - c))) *
      ((Fintype.card (QVert d)) ^ c) * (d ^ (v - c)) *
      (Fintype.card (QVert d) - v).factorial := by
  let S := Finset.univ.filter fun π : Equiv.Perm (QVert d) =>
    (activeVerts (overlapEdges d π)).card = v ∧ (activeComps (overlapEdges d π)).card = c
  let Cod := {A : Finset (QVert d) // A ∈ (Finset.univ : Finset (QVert d)).powersetCard c} ×
      {P : Finset ℕ // P ∈ (Finset.range v).powerset} ×
      (Fin (2 * (v - c)) → Fin d) ×
      (Fin c → QVert d) ×
      (Fin (v - c) → Fin d)
  let enc (π : {x : Equiv.Perm (QVert d) // x ∈ S}) : Cod :=
    let F := overlapEdges d π.1
    have hFsub : F ⊆ (hypercube d).edgeFinset := Finset.filter_subset _ _
    have hFv : (activeVerts F).card = v := (Finset.mem_filter.mp π.2).2.1
    have hFc : (activeComps F).card = c := (Finset.mem_filter.mp π.2).2.2
    let roots := sortVerts (compRoots F)
    let ks := roots.map (fun r => (compOf F r).card)
    have hpos_ks : ∀ k ∈ ks, 1 ≤ k := fun k hk => by
      rcases List.mem_map.mp hk with ⟨r, _, rfl⟩
      exact Finset.card_pos.mpr ⟨r, mem_compOf_self F r⟩
    have hsum_ks : ks.sum = v := by rw [list_sum_compOf_sortVerts hFsub, hFv]
    have hlen_roots : roots.length = c := by
      rw [sortVerts_length, (compRoots_spec hFsub).1, hFc]
    have hlen_ks : ks.length = c := by rw [List.length_map, hlen_roots]
    let csList := roots.map (coverCoords hFsub)
    have hcs_len : csList.flatten.length = 2 * (v - c) := by
      rw [List.length_flatten]
      have hmap : csList.map List.length = ks.map (fun k => 2 * (k - 1)) := by
        simp only [csList, ks, List.map_map]
        exact List.map_congr_left fun r _ => (coverCoords_spec hFsub r).1
      rw [hmap, list_sum_two_mul_pred_eq hpos_ks, hsum_ks, hlen_ks]
    let bsList := roots.map fun r => extractFlips hd π.1 (coverWalk F r) {r}
    have hbs_len : bsList.flatten.length = v - c := by
      rw [List.length_flatten]
      have hmap : bsList.map List.length = ks.map (fun k => k - 1) := by
        simp only [bsList, ks, List.map_map]
        refine List.map_congr_left fun r _ => ?_
        simp only [Function.comp_apply]
        rw [extractFlips_length hd π.1 (coverWalk F r) {r} (fun a ha => by
          rw [(coverWalk_spec F r).1.1] at ha; cases ha; exact Finset.mem_singleton_self r)]
        have htf : (coverWalk F r).toFinset = compOf F r := by
          ext x; simp [(coverWalk_spec F r).2.2 x]
        rw [htf, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (mem_compOf_self F r)),
          Finset.card_singleton]
      rw [hmap, list_sum_pred_eq hpos_ks, hsum_ks, hlen_ks]
    (⟨compRoots F, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [(compRoots_spec hFsub).1, hFc]⟩⟩,
     ⟨prefixSums 0 ks, Finset.mem_powerset.mpr fun x hx => by
        rw [Finset.mem_range]; have := prefixSums_lt_add_sum hpos_ks hx; omega⟩,
     fun j => csList.flatten.get (j.cast hcs_len.symm),
     fun j => π.1 (roots.get (j.cast hlen_roots.symm)),
     fun j => bsList.flatten.get (j.cast hbs_len.symm))
  -- Any two permutations in S with the same encoding have the same activeVerts and agree on it!
  have hfiber_agree : ∀ (π₁ π₂ : {x : Equiv.Perm (QVert d) // x ∈ S}), enc π₁ = enc π₂ →
      ∀ x ∈ activeVerts (overlapEdges d π₁.1), π₁.1 x = π₂.1 x := by
    intro π₁ π₂ heq x hx
    let F₁ := overlapEdges d π₁.1
    let F₂ := overlapEdges d π₂.1
    have hF₁ : F₁ ⊆ (hypercube d).edgeFinset := Finset.filter_subset _ _
    have hF₂ : F₂ ⊆ (hypercube d).edgeFinset := Finset.filter_subset _ _
    have hFv₁ : (activeVerts F₁).card = v := (Finset.mem_filter.mp π₁.2).2.1
    have hFv₂ : (activeVerts F₂).card = v := (Finset.mem_filter.mp π₂.2).2.1
    have hFc₁ : (activeComps F₁).card = c := (Finset.mem_filter.mp π₁.2).2.2
    have hFc₂ : (activeComps F₂).card = c := (Finset.mem_filter.mp π₂.2).2.2
    have hroots_eq : compRoots F₁ = compRoots F₂ := congrArg (fun t => t.1.1) heq
    let roots := sortVerts (compRoots F₁)
    have hroots_eq' : sortVerts (compRoots F₂) = roots := by simp [roots, hroots_eq]
    have hlen_roots₁ : roots.length = c := by
      rw [sortVerts_length, (compRoots_spec hF₁).1, hFc₁]
    have hpos₁ : ∀ k ∈ roots.map (fun r => (compOf F₁ r).card), 1 ≤ k := fun k hk => by
      rcases List.mem_map.mp hk with ⟨r, _, rfl⟩; exact Finset.card_pos.mpr ⟨r, mem_compOf_self F₁ r⟩
    have hpos₂ : ∀ k ∈ (sortVerts (compRoots F₂)).map (fun r => (compOf F₂ r).card), 1 ≤ k := fun k hk => by
      rcases List.mem_map.mp hk with ⟨r, _, rfl⟩; exact Finset.card_pos.mpr ⟨r, mem_compOf_self F₂ r⟩
    have hks_eq : roots.map (fun r => (compOf F₁ r).card) =
        (sortVerts (compRoots F₂)).map (fun r => (compOf F₂ r).card) :=
      prefixSums_inj hpos₁ hpos₂ (by
        rw [list_sum_compOf_sortVerts hF₁, list_sum_compOf_sortVerts hF₂, hFv₁, hFv₂])
        (congrArg (fun t => t.2.1.1) heq)
    -- Equal coverCoords per root
    have hcs_lens₁ : (roots.map (coverCoords hF₁)).map List.length =
        (roots.map (fun r => (compOf F₁ r).card)).map (fun k => 2 * (k - 1)) := by
      simp only [List.map_map]; exact List.map_congr_left fun r _ => (coverCoords_spec hF₁ r).1
    have hcs_lens₂ : ((sortVerts (compRoots F₂)).map (coverCoords hF₂)).map List.length =
        ((sortVerts (compRoots F₂)).map (fun r => (compOf F₂ r).card)).map (fun k => 2 * (k - 1)) := by
      simp only [List.map_map]; exact List.map_congr_left fun r _ => (coverCoords_spec hF₂ r).1
    have hcs_flat_len₁ : (roots.map (coverCoords hF₁)).flatten.length = 2 * (v - c) := by
      rw [List.length_flatten, hcs_lens₁, list_sum_two_mul_pred_eq hpos₁,
        list_sum_compOf_sortVerts hF₁, hFv₁, List.length_map, hlen_roots₁]
    have hcs_flat_len₂ : ((sortVerts (compRoots F₂)).map (coverCoords hF₂)).flatten.length = 2 * (v - c) := by
      rw [List.length_flatten, hcs_lens₂, list_sum_two_mul_pred_eq hpos₂,
        list_sum_compOf_sortVerts hF₂, hFv₂, List.length_map, hroots_eq', hlen_roots₁]
    have hcs_flat_eq : (roots.map (coverCoords hF₁)).flatten =
        ((sortVerts (compRoots F₂)).map (coverCoords hF₂)).flatten := by
      apply List.ext_get (by rw [hcs_flat_len₁, hcs_flat_len₂])
      intro i hi₁ hi₂
      have h1 := congrFun (congrArg (fun t => t.2.2.1) heq) ⟨i, by rw [← hcs_flat_len₁]; exact hi₁⟩
      exact h1
    have hcs_eq : roots.map (coverCoords hF₁) = (sortVerts (compRoots F₂)).map (coverCoords hF₂) :=
      list_flatten_inj_of_lengths (by rw [hcs_lens₁, hcs_lens₂, hks_eq]) hcs_flat_eq
    -- Equal bsList per root
    have hbs_lens₁ : (roots.map fun r => extractFlips hd π₁.1 (coverWalk F₁ r) {r}).map List.length =
        (roots.map (fun r => (compOf F₁ r).card)).map (fun k => k - 1) := by
      simp only [List.map_map]
      refine List.map_congr_left fun r _ => ?_
      simp only [Function.comp_apply]
      rw [extractFlips_length hd π₁.1 (coverWalk F₁ r) {r} (fun a ha => by
        rw [(coverWalk_spec F₁ r).1.1] at ha; cases ha; exact Finset.mem_singleton_self r)]
      have htf : (coverWalk F₁ r).toFinset = compOf F₁ r := by ext z; simp [(coverWalk_spec F₁ r).2.2 z]
      rw [htf, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (mem_compOf_self F₁ r)),
        Finset.card_singleton]
    have hbs_lens₂ : ((sortVerts (compRoots F₂)).map fun r => extractFlips hd π₂.1 (coverWalk F₂ r) {r}).map List.length =
        ((sortVerts (compRoots F₂)).map (fun r => (compOf F₂ r).card)).map (fun k => k - 1) := by
      simp only [List.map_map]
      refine List.map_congr_left fun r _ => ?_
      simp only [Function.comp_apply]
      rw [extractFlips_length hd π₂.1 (coverWalk F₂ r) {r} (fun a ha => by
        rw [(coverWalk_spec F₂ r).1.1] at ha; cases ha; exact Finset.mem_singleton_self r)]
      have htf : (coverWalk F₂ r).toFinset = compOf F₂ r := by ext z; simp [(coverWalk_spec F₂ r).2.2 z]
      rw [htf, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr (mem_compOf_self F₂ r)),
        Finset.card_singleton]
    have hbs_flat_len₁ : (roots.map fun r => extractFlips hd π₁.1 (coverWalk F₁ r) {r}).flatten.length = v - c := by
      rw [List.length_flatten, hbs_lens₁, list_sum_pred_eq hpos₁,
        list_sum_compOf_sortVerts hF₁, hFv₁, List.length_map, hlen_roots₁]
    have hbs_flat_len₂ : ((sortVerts (compRoots F₂)).map fun r => extractFlips hd π₂.1 (coverWalk F₂ r) {r}).flatten.length = v - c := by
      rw [List.length_flatten, hbs_lens₂, list_sum_pred_eq hpos₂,
        list_sum_compOf_sortVerts hF₂, hFv₂, List.length_map, hroots_eq', hlen_roots₁]
    have hbs_flat_eq : (roots.map fun r => extractFlips hd π₁.1 (coverWalk F₁ r) {r}).flatten =
        ((sortVerts (compRoots F₂)).map fun r => extractFlips hd π₂.1 (coverWalk F₂ r) {r}).flatten := by
      apply List.ext_get (by rw [hbs_flat_len₁, hbs_flat_len₂])
      intro i hi₁ hi₂
      have h1 := congrFun (congrArg (fun t => t.2.2.2.2) heq) ⟨i, by rw [← hbs_flat_len₁]; exact hi₁⟩
      exact h1
    have hbs_eq : roots.map (fun r => extractFlips hd π₁.1 (coverWalk F₁ r) {r}) =
        (sortVerts (compRoots F₂)).map (fun r => extractFlips hd π₂.1 (coverWalk F₂ r) {r}) :=
      list_flatten_inj_of_lengths (by rw [hbs_lens₁, hbs_lens₂, hks_eq]) hbs_flat_eq
    -- Find root r of x's component in F₁
    have hCmem : compOf F₁ x ∈ activeComps F₁ := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    rw [← (compRoots_spec hF₁).2.1] at hCmem
    rcases Finset.mem_image.mp hCmem with ⟨r, hrR, hrC⟩
    have hr_mem : r ∈ roots := mem_sortVerts.mpr hrR
    have hwalk_eq : coverWalk F₁ r = coverWalk F₂ r := by
      have hcr : coverCoords hF₁ r = coverCoords hF₂ r :=
        map_eq_apply_of_mem hroots_eq'.symm hcs_eq hr_mem
      rw [← (coverCoords_spec hF₁ r).2, ← (coverCoords_spec hF₂ r).2, hcr]
    have hroot_img_eq : π₁.1 r = π₂.1 r := by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr_mem
      have h1 := congrFun (congrArg (fun t => t.2.2.2.1) heq) ⟨i, by omega⟩
      have hi₂ : i < (sortVerts (compRoots F₂)).length := by rw [hroots_eq']; exact hi
      have hget₂ : (sortVerts (compRoots F₂)).get ⟨i, hi₂⟩ = roots.get ⟨i, hi⟩ := by
        simp [hroots_eq']
      have h1' : π₁.1 (roots.get ⟨i, hi⟩) = π₂.1 ((sortVerts (compRoots F₂)).get ⟨i, hi₂⟩) := h1
      rw [hget₂] at h1'
      exact h1'
    have hbs_r_eq : extractFlips hd π₁.1 (coverWalk F₁ r) {r} =
        extractFlips hd π₂.1 (coverWalk F₂ r) {r} :=
      map_eq_apply_of_mem hroots_eq'.symm hbs_eq hr_mem
    have hchain_of : ∀ (π : Equiv.Perm (QVert d)),
        (coverWalk (overlapEdges d π) r).IsChain (fun a b => (hypercube d).Adj (π a) (π b)) := by
      intro π
      exact (coverWalk_spec (overlapEdges d π) r).1.2.2.imp fun a b hab => by
        have hmemF : s(a, b) ∈ overlapEdges d π := (graphOf_adj_iff.mp hab).1
        have hmap : (s(a, b)).map π ∈ (hypercube d).edgeFinset := (Finset.mem_filter.mp hmemF).2
        simpa [Sym2.map_mk, mem_edgeFinset] using hmap
    have hx_walk : x ∈ ({r} : Finset (QVert d)) ∪ (coverWalk F₁ r).toFinset := by
      apply Finset.mem_union_right
      rw [List.mem_toFinset, (coverWalk_spec F₁ r).2.2, hrC]
      exact mem_compOf_self F₁ x
    have h1 := reconstructMap_extractFlips hd π₁.1 (coverWalk F₁ r) {r} (fun _ => π₁.1 r)
      (fun a ha => by rw [(coverWalk_spec F₁ r).1.1] at ha; cases ha; exact Finset.mem_singleton_self r)
      (hchain_of π₁.1) (fun y hy => by rw [Finset.mem_singleton.mp hy]) x hx_walk
    have h2 := reconstructMap_extractFlips hd π₂.1 (coverWalk F₂ r) {r} (fun _ => π₂.1 r)
      (fun a ha => by rw [(coverWalk_spec F₂ r).1.1] at ha; cases ha; exact Finset.mem_singleton_self r)
      (hchain_of π₂.1) (fun y hy => by rw [Finset.mem_singleton.mp hy]) x (by rwa [← hwalk_eq])
    rw [← h1, hbs_r_eq, hwalk_eq, hroot_img_eq, h2]
  -- Sum fiber sizes over image of enc on S.attach
  have hfib_le : ∀ y ∈ S.attach.image enc,
      (S.attach.filter fun π => enc π = y).card ≤ (Fintype.card (QVert d) - v).factorial := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨π₀, _, rfl⟩
    let U₀ := activeVerts (overlapEdges d π₀.1)
    have hU₀ : U₀.card = v := (Finset.mem_filter.mp π₀.2).2.1
    have hle_img : (S.attach.filter fun π => enc π = enc π₀).card ≤
        (Finset.univ.filter fun π : Equiv.Perm (QVert d) => ∀ x ∈ U₀, π x = π₀.1 x).card := by
      rw [← Finset.card_image_of_injective _ Subtype.val_injective]
      apply Finset.card_le_card
      intro π hπ
      rcases Finset.mem_image.mp hπ with ⟨π', hπ', rfl⟩
      rw [Finset.mem_filter] at hπ' ⊢
      refine ⟨Finset.mem_univ _, fun x hx => (hfiber_agree π₀ π' hπ'.2.symm x hx).symm⟩
    exact hle_img.trans (by rw [← hU₀]; exact card_perms_agreeOn_le U₀ π₀.1)
  calc S.card = S.attach.card := (Finset.card_attach).symm
    _ = ∑ y ∈ S.attach.image enc, (S.attach.filter fun π => enc π = y).card := by
        rw [Finset.card_eq_sum_card_image enc S.attach]
    _ ≤ ∑ _y ∈ S.attach.image enc, (Fintype.card (QVert d) - v).factorial :=
        Finset.sum_le_sum hfib_le
    _ = (S.attach.image enc).card * (Fintype.card (QVert d) - v).factorial := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ Fintype.card Cod * (Fintype.card (QVert d) - v).factorial :=
        Nat.mul_le_mul_right _ (Finset.card_le_univ _)
    _ = ((Fintype.card (QVert d)).choose c) * (2 ^ v) * (d ^ (2 * (v - c))) *
        ((Fintype.card (QVert d)) ^ c) * (d ^ (v - c)) *
        (Fintype.card (QVert d) - v).factorial := by
        simp [Cod, Fintype.card_prod, Fintype.card_coe,
          Finset.card_powerset, Finset.card_range, Fintype.card_fin, mul_assoc]

end WalkEncoding

section MatchingDecomposition

/-- Edges of `F` belonging to a connected component of size `2` (forming an isolated matching). -/
def matchingPart {d : ℕ} (F : Finset (Sym2 (QVert d))) : Finset (Sym2 (QVert d)) :=
  F.filter fun e => ∀ v ∈ e, (compOf F v).card = 2

/-- Edges of `F` belonging to a connected component of size `≥ 3`. -/
def nonMatchingPart {d : ℕ} (F : Finset (Sym2 (QVert d))) : Finset (Sym2 (QVert d)) :=
  F.filter fun e => ∃ v ∈ e, 3 ≤ (compOf F v).card

lemma compOf_eq_of_mem_edge {d : ℕ} {F : Finset (Sym2 (QVert d))}
    (hF : F ⊆ (hypercube d).edgeFinset) {e : Sym2 (QVert d)} (he : e ∈ F)
    {u v : QVert d} (hu : u ∈ e) (hv : v ∈ e) :
    compOf F u = compOf F v := by
  rcases e with ⟨a, b⟩
  have hne : a ≠ b := (hypercube d).ne_of_adj (mem_edgeFinset.mp (hF he))
  have hadj : (graphOf F).Adj a b := graphOf_adj_iff.mpr ⟨he, hne⟩
  rcases Sym2.mem_iff.mp hu with rfl | rfl <;> rcases Sym2.mem_iff.mp hv with rfl | rfl
  · rfl
  · exact (compOf_eq_of_mem (by simp [compOf, hadj.reachable])).symm
  · exact compOf_eq_of_mem (by simp [compOf, hadj.reachable])
  · rfl

lemma matchingPart_union_nonMatchingPart {d : ℕ} {F : Finset (Sym2 (QVert d))}
    (hF : F ⊆ (hypercube d).edgeFinset) :
    matchingPart F ∪ nonMatchingPart F = F := by
  ext e
  simp only [Finset.mem_union, matchingPart, nonMatchingPart, Finset.mem_filter]
  constructor
  · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  · intro he
    rcases e with ⟨a, b⟩
    have ha_act : a ∈ activeVerts F :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ a, s(a, b), he, Sym2.mem_mk_left a b⟩
    have hge2 : 2 ≤ (compOf F a).card :=
      two_le_card_of_mem_activeComps hF (Finset.mem_image.mpr ⟨a, ha_act, rfl⟩)
    by_cases h2 : (compOf F a).card = 2
    · left
      refine ⟨he, fun v hv => ?_⟩
      rw [compOf_eq_of_mem_edge hF he hv (Sym2.mem_mk_left a b), h2]
    · right
      exact ⟨he, a, Sym2.mem_mk_left a b, by omega⟩

lemma matchingPart_disjoint_nonMatchingPart {d : ℕ} (F : Finset (Sym2 (QVert d))) :
    Disjoint (matchingPart F) (nonMatchingPart F) := by
  rw [Finset.disjoint_left]
  intro e hm hnm
  rw [matchingPart, Finset.mem_filter] at hm
  rw [nonMatchingPart, Finset.mem_filter] at hnm
  rcases hnm.2 with ⟨v, hv, hge3⟩
  have h2 := hm.2 v hv
  omega

lemma card_matchingPart_add_nonMatchingPart {d : ℕ} {F : Finset (Sym2 (QVert d))}
    (hF : F ⊆ (hypercube d).edgeFinset) :
    (matchingPart F).card + (nonMatchingPart F).card = F.card := by
  rw [← Finset.card_union_of_disjoint (matchingPart_disjoint_nonMatchingPart F),
    matchingPart_union_nonMatchingPart hF]

lemma activeVerts_matchingPart_eq {d : ℕ} {F : Finset (Sym2 (QVert d))}
    (hF : F ⊆ (hypercube d).edgeFinset) :
    activeVerts (matchingPart F) = (activeVerts F).filter fun v => (compOf F v).card = 2 := by
  ext v
  simp only [activeVerts, matchingPart, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, ⟨he, h2⟩, hve⟩
    exact ⟨⟨e, he, hve⟩, h2 v hve⟩
  · rintro ⟨⟨e, he, hve⟩, h2⟩
    refine ⟨e, ⟨he, fun w hw => ?_⟩, hve⟩
    rw [compOf_eq_of_mem_edge hF he hw hve, h2]

lemma activeVerts_nonMatchingPart_eq {d : ℕ} {F : Finset (Sym2 (QVert d))}
    (hF : F ⊆ (hypercube d).edgeFinset) :
    activeVerts (nonMatchingPart F) = (activeVerts F).filter fun v => 3 ≤ (compOf F v).card := by
  ext v
  simp only [activeVerts, nonMatchingPart, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, ⟨he, u, hue, hge3⟩, hve⟩
    refine ⟨⟨e, he, hve⟩, ?_⟩
    rw [compOf_eq_of_mem_edge hF he hve hue]
    exact hge3
  · rintro ⟨⟨e, he, hve⟩, hge3⟩
    exact ⟨e, ⟨he, v, hve, hge3⟩, hve⟩

lemma activeVerts_matching_disjoint_nonMatching {d : ℕ} {F : Finset (Sym2 (QVert d))}
    (hF : F ⊆ (hypercube d).edgeFinset) :
    Disjoint (activeVerts (matchingPart F)) (activeVerts (nonMatchingPart F)) := by
  rw [activeVerts_matchingPart_eq hF, activeVerts_nonMatchingPart_eq hF, Finset.disjoint_left]
  intro v hm hnm
  rw [Finset.mem_filter] at hm hnm
  omega

lemma activeVerts_matching_union_nonMatching {d : ℕ} {F : Finset (Sym2 (QVert d))}
    (hF : F ⊆ (hypercube d).edgeFinset) :
    activeVerts (matchingPart F) ∪ activeVerts (nonMatchingPart F) = activeVerts F := by
  rw [activeVerts_matchingPart_eq hF, activeVerts_nonMatchingPart_eq hF]
  ext v
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  · intro hv
    have hge2 : 2 ≤ (compOf F v).card :=
      two_le_card_of_mem_activeComps hF (Finset.mem_image.mpr ⟨v, hv, rfl⟩)
    by_cases h2 : (compOf F v).card = 2
    · exact Or.inl ⟨hv, h2⟩
    · exact Or.inr ⟨hv, by omega⟩

lemma compOf_matchingPart_eq {d : ℕ} {F : Finset (Sym2 (QVert d))}
    (hF : F ⊆ (hypercube d).edgeFinset) {v : QVert d} (hv : v ∈ activeVerts (matchingPart F)) :
    compOf (matchingPart F) v = compOf F v := by
  rw [activeVerts_matchingPart_eq hF, Finset.mem_filter] at hv
  ext w
  simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hreach
    exact hreach.mono (fun a b hab => by
      rw [graphOf_adj_iff] at hab ⊢
      exact ⟨(Finset.mem_filter.mp hab.1).1, hab.2⟩)
  · intro hreach
    rcases hreach with ⟨p⟩
    have hcomp_v : (compOf F v).card = 2 := hv.2
    -- Every edge along walk p stays inside compOf F v (which has card 2), so belongs to matchingPart F
    have hwalk : ∀ {a b : QVert d} (q : (graphOf F).Walk a b),
        compOf F a = compOf F v → (graphOf (matchingPart F)).Reachable a b := by
      intro a b q
      induction q with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons a x b hadj q' ihq =>
        intro ha
        have he : s(a, x) ∈ F := (graphOf_adj_iff.mp hadj).1
        have hx : compOf F x = compOf F v := by
          rw [compOf_eq_of_mem_edge hF he (Sym2.mem_mk_right a x) (Sym2.mem_mk_left a x), ha]
        have he_m : s(a, x) ∈ matchingPart F := by
          rw [matchingPart, Finset.mem_filter]
          refine ⟨he, fun z hz => ?_⟩
          rw [compOf_eq_of_mem_edge hF he hz (Sym2.mem_mk_left a x), ha, hcomp_v]
        have hadj_m : (graphOf (matchingPart F)).Adj a x :=
          graphOf_adj_iff.mpr ⟨he_m, (graphOf_adj_iff.mp hadj).2⟩
        exact hadj_m.reachable.trans (ihq hx)
    exact hwalk p rfl

lemma compOf_nonMatchingPart_eq {d : ℕ} {F : Finset (Sym2 (QVert d))}
    (hF : F ⊆ (hypercube d).edgeFinset) {v : QVert d} (hv : v ∈ activeVerts (nonMatchingPart F)) :
    compOf (nonMatchingPart F) v = compOf F v := by
  rw [activeVerts_nonMatchingPart_eq hF, Finset.mem_filter] at hv
  ext w
  simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hreach
    exact hreach.mono (fun a b hab => by
      rw [graphOf_adj_iff] at hab ⊢
      exact ⟨(Finset.mem_filter.mp hab.1).1, hab.2⟩)
  · intro hreach
    rcases hreach with ⟨p⟩
    have hcomp_v : 3 ≤ (compOf F v).card := hv.2
    have hwalk : ∀ {a b : QVert d} (q : (graphOf F).Walk a b),
        compOf F a = compOf F v → (graphOf (nonMatchingPart F)).Reachable a b := by
      intro a b q
      induction q with
      | nil => intro _; exact SimpleGraph.Reachable.refl _
      | @cons a x b hadj q' ihq =>
        intro ha
        have he : s(a, x) ∈ F := (graphOf_adj_iff.mp hadj).1
        have hx : compOf F x = compOf F v := by
          rw [compOf_eq_of_mem_edge hF he (Sym2.mem_mk_right a x) (Sym2.mem_mk_left a x), ha]
        have he_nm : s(a, x) ∈ nonMatchingPart F := by
          rw [nonMatchingPart, Finset.mem_filter]
          exact ⟨he, a, Sym2.mem_mk_left a x, by rw [ha]; exact hcomp_v⟩
        have hadj_nm : (graphOf (nonMatchingPart F)).Adj a x :=
          graphOf_adj_iff.mpr ⟨he_nm, (graphOf_adj_iff.mp hadj).2⟩
        exact hadj_nm.reachable.trans (ihq hx)
    exact hwalk p rfl

lemma matchingPart_card_eq_comps {d : ℕ} {F : Finset (Sym2 (QVert d))}
    (hF : F ⊆ (hypercube d).edgeFinset) :
    (activeComps (matchingPart F)).card = (matchingPart F).card ∧
    (activeVerts (matchingPart F)).card = 2 * (matchingPart F).card := by
  have hMsub : matchingPart F ⊆ (hypercube d).edgeFinset :=
    (Finset.filter_subset _ _).trans hF
  -- Map each edge e ∈ matchingPart F to its 2-element vertex component
  have hbij : (matchingPart F).card = (activeComps (matchingPart F)).card := by
    refine Finset.card_bij (fun e _ => Finset.univ.filter fun v => v ∈ e) ?_ ?_ ?_
    · intro e he
      rcases e with ⟨a, b⟩
      have heF : s(a, b) ∈ F := (Finset.mem_filter.mp he).1
      have hne : a ≠ b := (hypercube d).ne_of_adj (mem_edgeFinset.mp (hF heF))
      have haM : a ∈ activeVerts (matchingPart F) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, s(a, b), he, Sym2.mem_mk_left a b⟩
      have h2 : (compOf F a).card = 2 := (Finset.mem_filter.mp he).2 a (Sym2.mem_mk_left a b)
      have hsub : (Finset.univ.filter fun v => v ∈ s(a, b)) ⊆ compOf F a := by
        intro v hv
        rw [Finset.mem_filter] at hv
        rcases Sym2.mem_iff.mp hv.2 with rfl | rfl
        · exact mem_compOf_self F v
        · simp only [compOf, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (graphOf_adj_iff.mpr ⟨heF, hne⟩).reachable
      have hcard_ab : (Finset.univ.filter fun v => v ∈ s(a, b)).card = 2 := by
        have : (Finset.univ.filter fun v => v ∈ s(a, b)) = ({a, b} : Finset (QVert d)) := by
          ext v; simp [Sym2.mem_iff]
        rw [this, Finset.card_pair hne]
      have heq_comp : (Finset.univ.filter fun v => v ∈ s(a, b)) = compOf (matchingPart F) a := by
        rw [compOf_matchingPart_eq hF haM]
        exact Finset.eq_of_subset_of_card_le hsub (by omega)
      rw [heq_comp]
      exact Finset.mem_image.mpr ⟨a, haM, rfl⟩
    · intro e₁ he₁ e₂ he₂ heq
      rcases e₁ with ⟨a₁, b₁⟩
      rcases e₂ with ⟨a₂, b₂⟩
      have hmem : ∀ v, v ∈ s(a₁, b₁) ↔ v ∈ s(a₂, b₂) := fun v => by
        have := Finset.ext_iff.mp heq v
        simpa using this
      have h1 := (hmem a₁).mp (Sym2.mem_mk_left a₁ b₁)
      have h2 := (hmem b₁).mp (Sym2.mem_mk_right a₁ b₁)
      have hne₁ : a₁ ≠ b₁ := (hypercube d).ne_of_adj (mem_edgeFinset.mp (hMsub he₁))
      rcases Sym2.mem_iff.mp h1 with rfl | rfl <;> rcases Sym2.mem_iff.mp h2 with rfl | rfl
      · exact absurd rfl hne₁
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hne₁
    · intro C hC
      rcases Finset.mem_image.mp hC with ⟨u, huM, rfl⟩
      rcases (Finset.mem_filter.mp huM).2 with ⟨e, heM, hue⟩
      refine ⟨e, heM, ?_⟩
      rcases e with ⟨a, b⟩
      have heF : s(a, b) ∈ F := (Finset.mem_filter.mp heM).1
      have hne : a ≠ b := (hypercube d).ne_of_adj (mem_edgeFinset.mp (hF heF))
      have h2 : (compOf F u).card = 2 := (Finset.mem_filter.mp heM).2 u hue
      have hsub : (Finset.univ.filter fun v => v ∈ s(a, b)) ⊆ compOf F u := by
        intro v hv
        rw [Finset.mem_filter] at hv
        rw [← compOf_eq_of_mem_edge hF heF hv.2 hue]
        exact mem_compOf_self F v
      have hcard_ab : (Finset.univ.filter fun v => v ∈ s(a, b)).card = 2 := by
        have : (Finset.univ.filter fun v => v ∈ s(a, b)) = ({a, b} : Finset (QVert d)) := by
          ext v; simp [Sym2.mem_iff]
        rw [this, Finset.card_pair hne]
      rw [compOf_matchingPart_eq hF huM]
      exact Finset.eq_of_subset_of_card_le hsub (by rw [h2, hcard_ab])
  refine ⟨hbij.symm, ?_⟩
  rw [← sum_card_activeComps hMsub]
  have hall2 : ∀ C ∈ activeComps (matchingPart F), C.card = 2 := by
    intro C hC
    rcases Finset.mem_image.mp hC with ⟨u, huM, rfl⟩
    rw [compOf_matchingPart_eq hF huM]
    rw [activeVerts_matchingPart_eq hF, Finset.mem_filter] at huM
    exact huM.2
  rw [Finset.sum_congr rfl hall2, Finset.sum_const, smul_eq_mul, hbij.symm, mul_comm]

lemma three_mul_comps_le_verts_nonMatching {d : ℕ} {F : Finset (Sym2 (QVert d))}
    (hF : F ⊆ (hypercube d).edgeFinset) :
    3 * (activeComps (nonMatchingPart F)).card ≤ (activeVerts (nonMatchingPart F)).card := by
  have hNMsub : nonMatchingPart F ⊆ (hypercube d).edgeFinset :=
    (Finset.filter_subset _ _).trans hF
  rw [← sum_card_activeComps hNMsub]
  calc 3 * (activeComps (nonMatchingPart F)).card
      = ∑ _C ∈ activeComps (nonMatchingPart F), 3 := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ C ∈ activeComps (nonMatchingPart F), C.card := by
        refine Finset.sum_le_sum fun C hC => ?_
        rcases Finset.mem_image.mp hC with ⟨u, huNM, rfl⟩
        rw [compOf_nonMatchingPart_eq hF huNM]
        rw [activeVerts_nonMatchingPart_eq hF, Finset.mem_filter] at huNM
        exact huNM.2

lemma activeComps_card_split {d : ℕ} {F : Finset (Sym2 (QVert d))}
    (hF : F ⊆ (hypercube d).edgeFinset) :
    (activeComps F).card =
      (matchingPart F).card + (activeComps (nonMatchingPart F)).card := by
  rw [← (matchingPart_card_eq_comps hF).1]
  have hdisj : Disjoint (activeComps (matchingPart F)) (activeComps (nonMatchingPart F)) := by
    rw [Finset.disjoint_left]
    intro C hCm hCnm
    rcases Finset.mem_image.mp hCm with ⟨u, huM, rfl⟩
    rcases Finset.mem_image.mp hCnm with ⟨v, hvNM, hEq⟩
    have h2 : (compOf (matchingPart F) u).card = 2 := by
      rw [compOf_matchingPart_eq hF huM]
      rw [activeVerts_matchingPart_eq hF, Finset.mem_filter] at huM
      exact huM.2
    have h3 : 3 ≤ (compOf (nonMatchingPart F) v).card := by
      rw [compOf_nonMatchingPart_eq hF hvNM]
      rw [activeVerts_nonMatchingPart_eq hF, Finset.mem_filter] at hvNM
      exact hvNM.2
    rw [hEq] at h3
    omega
  have hunion : activeComps (matchingPart F) ∪ activeComps (nonMatchingPart F) = activeComps F := by
    ext C
    simp only [Finset.mem_union, activeComps, Finset.mem_image]
    constructor
    · rintro (⟨u, huM, rfl⟩ | ⟨u, huNM, rfl⟩)
      · rw [compOf_matchingPart_eq hF huM]
        rw [activeVerts_matchingPart_eq hF, Finset.mem_filter] at huM
        exact ⟨u, huM.1, rfl⟩
      · rw [compOf_nonMatchingPart_eq hF huNM]
        rw [activeVerts_nonMatchingPart_eq hF, Finset.mem_filter] at huNM
        exact ⟨u, huNM.1, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      have hmem : u ∈ activeVerts (matchingPart F) ∪ activeVerts (nonMatchingPart F) := by
        rw [activeVerts_matching_union_nonMatching hF]; exact hu
      rcases Finset.mem_union.mp hmem with huM | huNM
      · left; exact ⟨u, huM, compOf_matchingPart_eq hF huM⟩
      · right; exact ⟨u, huNM, compOf_nonMatchingPart_eq hF huNM⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

end MatchingDecomposition

end

end HypercubeRandom
