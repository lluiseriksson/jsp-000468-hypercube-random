import HypercubeRandom.ForestCount
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open scoped BigOperators Classical Finset
open Finset SimpleGraph

namespace HypercubeRandom

noncomputable section

/-!
# The Uniform Graph Model `G(2^d, M)` and Exact Second-Moment Framework

This module defines the uniform random graph model `G(2^d, M)` on vertex set `QVert d = Fin d → Bool`,
proves the exact Paley–Zygmund second-moment lower bound for containing a copy of `Q_d`,
and proves the two exact falling-factorial upper bounds on the edge-overlap correlation ratio
`gnmRatio N M m s`:
1. All-`s` bound: `gnmRatio N M m s ≤ p₁⁻¹ ^ s` where `p₁ = (M - m) / (N - m)`.
2. Small-`s` bound with exponential cancellation:
   `gnmRatio N M m s ≤ exp (- m^2 (N - M) / (N M)) * (exp (m (N - M) / (N M)) / p₁) ^ s`.
-/

/-- The finset of all simple graphs on `QVert d` having exactly `M` edges. -/
def gnmGraphs (d M : ℕ) : Finset (SimpleGraph (QVert d)) :=
  Finset.univ.filter fun G : SimpleGraph (QVert d) => G.edgeFinset.card = M

/-- Uniform probability of a graph predicate `P` in `G(2^d, M)`. -/
def probGnm (d M : ℕ) (P : SimpleGraph (QVert d) → Prop) : ℝ :=
  (((gnmGraphs d M).filter P).card : ℝ) / ((gnmGraphs d M).card : ℝ)

/-- Total number of potential edges in `K_{2^d}`, equal to `C(2^d, 2)`. -/
abbrev totalPairs (d : ℕ) : ℕ := (Fintype.card (QVert d)).choose 2

lemma card_edgeFinset_top_qvert (d : ℕ) :
    (⊤ : SimpleGraph (QVert d)).edgeFinset.card = totalPairs d := by
  simpa [totalPairs] using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := QVert d)

/-- Bijection between simple graphs on `QVert d` and subsets of `(⊤ : SimpleGraph (QVert d)).edgeFinset`. -/
lemma edgeFinset_subset_top {d : ℕ} (G : SimpleGraph (QVert d)) :
    G.edgeFinset ⊆ (⊤ : SimpleGraph (QVert d)).edgeFinset := by
  intro e he
  rw [mem_edgeFinset] at he ⊢
  exact SimpleGraph.edgeSet_mono le_top he

lemma edgeFinset_fromEdgeSet_of_subset_top {d : ℕ} {E : Finset (Sym2 (QVert d))}
    {inst : Fintype (SimpleGraph.fromEdgeSet (E : Set (Sym2 (QVert d)))).edgeSet}
    (hE : E ⊆ (⊤ : SimpleGraph (QVert d)).edgeFinset) :
    @SimpleGraph.edgeFinset _ (SimpleGraph.fromEdgeSet (E : Set (Sym2 (QVert d)))) inst = E := by
  ext e
  rw [@mem_edgeFinset _ _ e inst, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Finset.mem_coe]
  constructor
  · exact fun h => h.1
  · intro he
    refine ⟨he, ?_⟩
    have htop : e ∈ (⊤ : SimpleGraph (QVert d)).edgeSet := mem_edgeFinset.mp (hE he)
    exact (SimpleGraph.not_isDiag_of_mem_edgeSet _ htop)

/-- Number of simple graphs on `QVert d` with `M` edges is `C(N, M)`. -/
theorem card_gnmGraphs (d M : ℕ) :
    (gnmGraphs d M).card = (totalPairs d).choose M := by
  rw [← card_edgeFinset_top_qvert d, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun G _ => G.edgeFinset) ?_ ?_ ?_
  · intro G hG
    rw [Finset.mem_powersetCard]
    exact ⟨edgeFinset_subset_top G, (Finset.mem_filter.mp hG).2⟩
  · intro G₁ _ G₂ _ heq
    apply SimpleGraph.edgeFinset_inj.mp heq
  · intro E hE
    rw [Finset.mem_powersetCard] at hE
    refine ⟨SimpleGraph.fromEdgeSet (E : Set (Sym2 (QVert d))), ?_,
      edgeFinset_fromEdgeSet_of_subset_top hE.1⟩
    rw [gnmGraphs, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by rw [edgeFinset_fromEdgeSet_of_subset_top hE.1, hE.2]⟩

/-- Number of simple graphs `G ∈ gnmGraphs d M` containing a fixed subgraph `H` with `k` edges
is `C(N - k, M - k)` (whenever `k ≤ M`). -/
theorem card_gnmGraphs_superset (d M : ℕ) (H : SimpleGraph (QVert d))
    (hkM : H.edgeFinset.card ≤ M) :
    ((gnmGraphs d M).filter fun G => H ≤ G).card =
    (totalPairs d - H.edgeFinset.card).choose (M - H.edgeFinset.card) := by
  have hsub_top : H.edgeFinset ⊆ (⊤ : SimpleGraph (QVert d)).edgeFinset := edgeFinset_subset_top H
  have hcard_sdiff : ((⊤ : SimpleGraph (QVert d)).edgeFinset \ H.edgeFinset).card =
      totalPairs d - H.edgeFinset.card := by
    rw [Finset.card_sdiff_of_subset hsub_top, card_edgeFinset_top_qvert d]
  rw [← hcard_sdiff, ← Finset.card_powersetCard]
  refine Finset.card_bij (fun G _ => G.edgeFinset \ H.edgeFinset) ?_ ?_ ?_
  · intro G hG
    rw [Finset.mem_filter, gnmGraphs, Finset.mem_filter] at hG
    have hHleG : H.edgeFinset ⊆ G.edgeFinset := by
      intro e he
      rw [mem_edgeFinset] at he ⊢
      exact SimpleGraph.edgeSet_mono hG.2 he
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff (edgeFinset_subset_top G) (Finset.Subset.refl _), ?_⟩
    rw [Finset.card_sdiff_of_subset hHleG, hG.1.2]
  · intro G₁ hG₁ G₂ hG₂ heq
    rw [Finset.mem_filter] at hG₁ hG₂
    have h1 : H.edgeFinset ⊆ G₁.edgeFinset := fun e he =>
      mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hG₁.2 (mem_edgeFinset.mp he))
    have h2 : H.edgeFinset ⊆ G₂.edgeFinset := fun e he =>
      mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hG₂.2 (mem_edgeFinset.mp he))
    apply SimpleGraph.edgeFinset_inj.mp
    rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
  · intro E hE
    rw [Finset.mem_powersetCard] at hE
    have hdisj : Disjoint H.edgeFinset E := Finset.disjoint_of_subset_right hE.1 disjoint_sdiff_self_right
    have hunion_sub : H.edgeFinset ∪ E ⊆ (⊤ : SimpleGraph (QVert d)).edgeFinset :=
      Finset.union_subset hsub_top (hE.1.trans Finset.sdiff_subset)
    let G := SimpleGraph.fromEdgeSet ((H.edgeFinset ∪ E : Finset (Sym2 (QVert d))) : Set (Sym2 (QVert d)))
    have hGe : ∀ {inst : Fintype G.edgeSet}, @SimpleGraph.edgeFinset _ G inst = H.edgeFinset ∪ E :=
      fun {_} => edgeFinset_fromEdgeSet_of_subset_top hunion_sub
    refine ⟨G, ?_, ?_⟩
    · rw [Finset.mem_filter, gnmGraphs, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hGe, Finset.card_union_of_disjoint hdisj, hE.2]
        omega
      · intro u v huv
        have hmem : s(u, v) ∈ G.edgeFinset := by
          rw [hGe]; exact Finset.mem_union_left E (mem_edgeFinset.mpr huv)
        exact mem_edgeFinset.mp hmem
    · rw [hGe, Finset.union_sdiff_cancel_left hdisj]

/-- Transported copy of `hypercube d` under a vertex permutation `π`. -/
def cubeCopy (d : ℕ) (π : Equiv.Perm (QVert d)) : SimpleGraph (QVert d) :=
  (hypercube d).comap π.symm

lemma cubeCopy_adj (d : ℕ) (π : Equiv.Perm (QVert d)) (x y : QVert d) :
    (cubeCopy d π).Adj x y ↔ (hypercube d).Adj (π.symm x) (π.symm y) :=
  Iff.rfl

lemma cubeCopy_le_iff (d : ℕ) (π : Equiv.Perm (QVert d)) (G : SimpleGraph (QVert d)) :
    cubeCopy d π ≤ G ↔ ∀ u v : QVert d, (hypercube d).Adj u v → G.Adj (π u) (π v) := by
  constructor
  · intro h u v huv
    apply h
    rw [cubeCopy_adj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    exact huv
  · intro h x y hxy
    have := h (π.symm x) (π.symm y) hxy
    simpa using this

lemma isContained_of_cubeCopy_le {d : ℕ} {π : Equiv.Perm (QVert d)} {G : SimpleGraph (QVert d)}
    (h : cubeCopy d π ≤ G) : (hypercube d).IsContained G :=
  ⟨⟨⟨π, fun huv => (cubeCopy_le_iff d π G).mp h _ _ huv⟩, π.injective⟩⟩

lemma cubeCopy_edgeFinset (d : ℕ) (π : Equiv.Perm (QVert d)) :
    (cubeCopy d π).edgeFinset = (hypercube d).edgeFinset.image (Sym2.map π) := by
  ext e
  rw [mem_edgeFinset, Finset.mem_image]
  induction e using Sym2.ind with
  | _ x y =>
    constructor
    · intro hxy
      refine ⟨s(π.symm x, π.symm y), mem_edgeFinset.mpr hxy, ?_⟩
      simp [Sym2.map_mk]
    · rintro ⟨e₀, he₀, heq⟩
      induction e₀ using Sym2.ind with
      | _ u v =>
        have huv : (hypercube d).Adj u v := mem_edgeFinset.mp he₀
        simp only [Sym2.map_mk, Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simpa [cubeCopy_adj] using huv
        · simpa [cubeCopy_adj] using huv.symm

lemma cubeCopy_edgeFinset_card (d : ℕ) (π : Equiv.Perm (QVert d)) :
    (cubeCopy d π).edgeFinset.card = (hypercube d).edgeFinset.card := by
  rw [cubeCopy_edgeFinset]
  exact Finset.card_image_of_injective _ (Sym2.map.injective π.injective)

lemma cubeCopy_inter_card (d : ℕ) (π₁ π₂ : Equiv.Perm (QVert d)) :
    ((cubeCopy d π₁).edgeFinset ∩ (cubeCopy d π₂).edgeFinset).card =
    (overlapEdges d (π₂⁻¹ * π₁)).card := by
  refine Finset.card_bij (fun e _ => e.map π₁.symm) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_inter, cubeCopy_edgeFinset, cubeCopy_edgeFinset, Finset.mem_image,
      Finset.mem_image] at he
    rcases he.1 with ⟨e₁, he₁, rfl⟩
    rcases he.2 with ⟨e₂, he₂, heq⟩
    have hmap_symm : (Sym2.map π₁ e₁).map π₁.symm = e₁ := by
      rw [Sym2.map_map]; simp
    rw [hmap_symm, overlapEdges, Finset.mem_filter]
    refine ⟨he₁, ?_⟩
    have h2 : e₁.map (π₂⁻¹ * π₁) = e₂ := by
      have : (e₂.map π₂).map π₂.symm = e₂ := by rw [Sym2.map_map]; simp
      rw [← this, heq, Sym2.map_map]
      rfl
    rw [h2]
    exact he₂
  · intro e₁ _ e₂ _ heq
    exact Sym2.map.injective π₁.symm.injective heq
  · intro e₀ he₀
    rw [overlapEdges, Finset.mem_filter] at he₀
    refine ⟨e₀.map π₁, ?_, ?_⟩
    · rw [Finset.mem_inter, cubeCopy_edgeFinset, cubeCopy_edgeFinset, Finset.mem_image,
        Finset.mem_image]
      refine ⟨⟨e₀, he₀.1, rfl⟩, ⟨e₀.map (π₂⁻¹ * π₁), he₀.2, ?_⟩⟩
      rw [Sym2.map_map]
      congr 1
      ext x
      simp
    · rw [Sym2.map_map]; simp

lemma cubeCopy_sup_edgeFinset_card (d : ℕ) (π₁ π₂ : Equiv.Perm (QVert d))
    [Fintype (cubeCopy d π₁ ⊔ cubeCopy d π₂).edgeSet] :
    (cubeCopy d π₁ ⊔ cubeCopy d π₂).edgeFinset.card =
    2 * (hypercube d).edgeFinset.card - (overlapEdges d (π₂⁻¹ * π₁)).card := by
  have hunion : (cubeCopy d π₁ ⊔ cubeCopy d π₂).edgeFinset =
      (cubeCopy d π₁).edgeFinset ∪ (cubeCopy d π₂).edgeFinset := by
    ext e
    simp only [mem_edgeFinset, Finset.mem_union, SimpleGraph.edgeSet_sup, Set.mem_union]
  rw [hunion]
  have hiu := Finset.card_union_add_card_inter (cubeCopy d π₁).edgeFinset (cubeCopy d π₂).edgeFinset
  rw [cubeCopy_edgeFinset_card, cubeCopy_edgeFinset_card, cubeCopy_inter_card] at hiu
  omega

/-- Exact edge-overlap correlation ratio in `G(N, M)` for two copies of an `m`-edge graph
sharing `s` edges. -/
def gnmRatio (N M m s : ℕ) : ℝ :=
  ((N.choose M : ℝ) * ((N - (2 * m - s)).choose (M - (2 * m - s)) : ℝ)) /
    (((N - m).choose (M - m) : ℝ) ^ 2)

/-- **Exact Paley–Zygmund Second-Moment Bound in `G(2^d, M)`**:
Whenever `2 * m ≤ M ≤ N`, the probability that `G(2^d, M)` contains a copy of `Q_d` is at least
`1 / ((1 / n!) * ∑ σ : Perm (QVert d), gnmRatio N M m (overlapEdges d σ).card)`. -/
theorem gnm_second_moment_bound (d M : ℕ)
    (h2mM : 2 * (hypercube d).edgeFinset.card ≤ M) (hMN : M ≤ totalPairs d) :
    let N := totalPairs d
    let m := (hypercube d).edgeFinset.card
    let n := Fintype.card (QVert d)
    (1 : ℝ) / ((1 / (n.factorial : ℝ)) *
      ∑ σ : Equiv.Perm (QVert d), gnmRatio N M m (overlapEdges d σ).card) ≤
    probGnm d M (fun G => (hypercube d).IsContained G) := by
  intro N m n
  let Ω := gnmGraphs d M
  let S := Ω.filter fun G => (hypercube d).IsContained G
  let X (G : SimpleGraph (QVert d)) : ℝ :=
    ((Finset.univ.filter fun π : Equiv.Perm (QVert d) => cubeCopy d π ≤ G).card : ℝ)
  have hΩ_card : Ω.card = N.choose M := card_gnmGraphs d M
  have hΩ_pos : (0 : ℝ) < (Ω.card : ℝ) := by
    rw [hΩ_card]; exact Nat.cast_pos.mpr (Nat.choose_pos hMN)
  have hNm_pos : (0 : ℝ) < ((N - m).choose (M - m) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hnfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  -- First moment: ∑ G ∈ Ω, X G = n! * C(N - m, M - m)
  have hE1 : ∑ G ∈ Ω, X G = (n.factorial : ℝ) * ((N - m).choose (M - m) : ℝ) := by
    have hnat : ∑ G ∈ Ω, (Finset.univ.filter fun π : Equiv.Perm (QVert d) => cubeCopy d π ≤ G).card =
        n.factorial * (N - m).choose (M - m) := by
      calc ∑ G ∈ Ω, (Finset.univ.filter fun π : Equiv.Perm (QVert d) => cubeCopy d π ≤ G).card
          = ∑ G ∈ Ω, ∑ π : Equiv.Perm (QVert d), if cubeCopy d π ≤ G then 1 else 0 := by
            refine Finset.sum_congr rfl fun G _ => ?_
            rw [Finset.card_filter]
        _ = ∑ π : Equiv.Perm (QVert d), ∑ G ∈ Ω, if cubeCopy d π ≤ G then 1 else 0 :=
            Finset.sum_comm
        _ = ∑ π : Equiv.Perm (QVert d), (Ω.filter fun G => cubeCopy d π ≤ G).card := by
            refine Finset.sum_congr rfl fun π _ => ?_
            rw [Finset.card_filter]
        _ = ∑ _π : Equiv.Perm (QVert d), (N - m).choose (M - m) := by
            refine Finset.sum_congr rfl fun π _ => ?_
            rw [card_gnmGraphs_superset d M (cubeCopy d π) (by rw [cubeCopy_edgeFinset_card]; omega),
              cubeCopy_edgeFinset_card]
        _ = n.factorial * (N - m).choose (M - m) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, smul_eq_mul]
    simp only [X, ← Nat.cast_sum, hnat, Nat.cast_mul]
  -- Second moment: ∑ G ∈ Ω, (X G)^2 = n! * ∑ σ, C(N - (2m - |F(σ)|), M - (2m - |F(σ)|))
  have hE2 : ∑ G ∈ Ω, (X G) ^ 2 = (n.factorial : ℝ) *
      ∑ σ : Equiv.Perm (QVert d),
        ((N - (2 * m - (overlapEdges d σ).card)).choose (M - (2 * m - (overlapEdges d σ).card)) : ℝ) := by
    have hnat : ∑ G ∈ Ω,
        ((Finset.univ.filter fun π : Equiv.Perm (QVert d) => cubeCopy d π ≤ G).card) ^ 2 =
        n.factorial * ∑ σ : Equiv.Perm (QVert d),
          (N - (2 * m - (overlapEdges d σ).card)).choose (M - (2 * m - (overlapEdges d σ).card)) := by
      have hsq : ∀ G : SimpleGraph (QVert d),
          ((Finset.univ.filter fun π : Equiv.Perm (QVert d) => cubeCopy d π ≤ G).card) ^ 2 =
          ∑ π₁ : Equiv.Perm (QVert d), ∑ π₂ : Equiv.Perm (QVert d),
            if cubeCopy d π₁ ⊔ cubeCopy d π₂ ≤ G then 1 else 0 := by
        intro G
        rw [sq, Finset.card_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun π₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun π₂ _ => ?_
        by_cases h1 : cubeCopy d π₁ ≤ G <;> by_cases h2 : cubeCopy d π₂ ≤ G <;>
          simp [h1, h2, sup_le_iff]
      calc ∑ G ∈ Ω, ((Finset.univ.filter fun π : Equiv.Perm (QVert d) => cubeCopy d π ≤ G).card) ^ 2
          = ∑ G ∈ Ω, ∑ π₁ : Equiv.Perm (QVert d), ∑ π₂ : Equiv.Perm (QVert d),
              if cubeCopy d π₁ ⊔ cubeCopy d π₂ ≤ G then 1 else 0 :=
            Finset.sum_congr rfl fun G _ => hsq G
        _ = ∑ π₁ : Equiv.Perm (QVert d), ∑ π₂ : Equiv.Perm (QVert d),
              ∑ G ∈ Ω, if cubeCopy d π₁ ⊔ cubeCopy d π₂ ≤ G then 1 else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun π₁ _ => Finset.sum_comm
        _ = ∑ π₁ : Equiv.Perm (QVert d), ∑ π₂ : Equiv.Perm (QVert d),
              (N - (2 * m - (overlapEdges d (π₂⁻¹ * π₁)).card)).choose
                (M - (2 * m - (overlapEdges d (π₂⁻¹ * π₁)).card)) := by
            refine Finset.sum_congr rfl fun π₁ _ => Finset.sum_congr rfl fun π₂ _ => ?_
            rw [← Finset.card_filter, card_gnmGraphs_superset d M (cubeCopy d π₁ ⊔ cubeCopy d π₂) (by
              rw [cubeCopy_sup_edgeFinset_card]; omega), cubeCopy_sup_edgeFinset_card]
        _ = ∑ π₂ : Equiv.Perm (QVert d), ∑ π₁ : Equiv.Perm (QVert d),
              (N - (2 * m - (overlapEdges d (π₂⁻¹ * π₁)).card)).choose
                (M - (2 * m - (overlapEdges d (π₂⁻¹ * π₁)).card)) := Finset.sum_comm
        _ = ∑ _π₂ : Equiv.Perm (QVert d), ∑ σ : Equiv.Perm (QVert d),
              (N - (2 * m - (overlapEdges d σ).card)).choose
                (M - (2 * m - (overlapEdges d σ).card)) := by
            refine Finset.sum_congr rfl fun π₂ _ => ?_
            exact Fintype.sum_equiv (Equiv.mulLeft π₂⁻¹) _ _ fun _ => rfl
        _ = n.factorial * ∑ σ : Equiv.Perm (QVert d),
              (N - (2 * m - (overlapEdges d σ).card)).choose
                (M - (2 * m - (overlapEdges d σ).card)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, smul_eq_mul]
    have hcast : ∑ G ∈ Ω, (X G) ^ 2 =
        ((∑ G ∈ Ω, ((Finset.univ.filter fun π : Equiv.Perm (QVert d) => cubeCopy d π ≤ G).card) ^ 2 : ℕ) : ℝ) := by
      simp [X]
    rw [hcast, hnat, Nat.cast_mul, Nat.cast_sum]
  -- Support of X is contained in S, so ∑ G ∈ Ω, X G = ∑ G ∈ S, X G
  have hsum_eq_S : ∑ G ∈ Ω, X G = ∑ G ∈ S, X G := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun G hG hGS => ?_
    have hempty : (Finset.univ.filter fun π : Equiv.Perm (QVert d) => cubeCopy d π ≤ G) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro π hπ
      rw [Finset.mem_filter] at hπ
      exact hGS (Finset.mem_filter.mpr ⟨hG, isContained_of_cubeCopy_le hπ.2⟩)
    simp [X, hempty]
  -- Cauchy–Schwarz on S: (∑_{G ∈ S} X G)^2 ≤ |S| * ∑_{G ∈ S} (X G)^2 ≤ |S| * ∑_{G ∈ Ω} (X G)^2
  have hCS_S : (∑ G ∈ S, X G) ^ 2 ≤ (S.card : ℝ) * ∑ G ∈ S, (X G) ^ 2 := by
    have h0 : (0 : ℝ) ≤ ∑ a ∈ S, ∑ b ∈ S, (X a - X b) ^ 2 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
    have hexpand : ∑ a ∈ S, ∑ b ∈ S, (X a - X b) ^ 2 =
        2 * ((S.card : ℝ) * ∑ a ∈ S, (X a) ^ 2 - (∑ a ∈ S, X a) ^ 2) := by
      have h1 : ∀ a ∈ S, ∑ b ∈ S, (X a - X b) ^ 2 =
          (S.card : ℝ) * (X a) ^ 2 - 2 * X a * (∑ b ∈ S, X b) + ∑ b ∈ S, (X b) ^ 2 := by
        intro a _
        calc ∑ b ∈ S, (X a - X b) ^ 2
            = ∑ b ∈ S, ((X a) ^ 2 - 2 * X a * X b + (X b) ^ 2) :=
              Finset.sum_congr rfl fun b _ => by ring
          _ = (∑ _b ∈ S, (X a) ^ 2) - (∑ b ∈ S, 2 * X a * X b) + ∑ b ∈ S, (X b) ^ 2 := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = (S.card : ℝ) * (X a) ^ 2 - 2 * X a * (∑ b ∈ S, X b) + ∑ b ∈ S, (X b) ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have h2 : ∑ a ∈ S, 2 * X a * (∑ b ∈ S, X b) = 2 * (∑ a ∈ S, X a) ^ 2 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, sq]; ring
      rw [h2]; ring
    linarith
  have hCS : (∑ G ∈ Ω, X G) ^ 2 ≤ (S.card : ℝ) * ∑ G ∈ Ω, (X G) ^ 2 := by
    rw [hsum_eq_S]
    calc (∑ G ∈ S, X G) ^ 2
        ≤ (S.card : ℝ) * ∑ G ∈ S, (X G) ^ 2 := hCS_S
      _ ≤ (S.card : ℝ) * ∑ G ∈ Ω, (X G) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun G _ _ => sq_nonneg (X G)
  set R_avg : ℝ := (1 / (n.factorial : ℝ)) *
      ∑ σ : Equiv.Perm (QVert d), gnmRatio N M m (overlapEdges d σ).card
  have hR_eq : R_avg = ((Ω.card : ℝ) * ∑ G ∈ Ω, (X G) ^ 2) / (∑ G ∈ Ω, X G) ^ 2 := by
    rw [hΩ_card, hE1, hE2]
    simp only [R_avg, gnmRatio]
    rw [← Finset.sum_div, ← Finset.mul_sum]
    field_simp [hnfac_pos.ne', hNm_pos.ne']
  have hE1_pos : 0 < ∑ G ∈ Ω, X G := by rw [hE1]; exact mul_pos hnfac_pos hNm_pos
  have hE2_pos : 0 < ∑ G ∈ Ω, (X G) ^ 2 := by
    by_contra hle
    push Not at hle
    have h0 : (∑ G ∈ Ω, X G) ^ 2 ≤ 0 := hCS.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle)
    nlinarith [sq_pos_of_pos hE1_pos]
  change 1 / R_avg ≤ (S.card : ℝ) / (Ω.card : ℝ)
  rw [hR_eq, one_div_div, div_le_div_iff₀ (mul_pos hΩ_pos hE2_pos) hΩ_pos]
  nlinarith [hCS, hΩ_pos]

section RatioBounds

/-- Falling-factorial identity for binomial ratio:
`C(N - k, M - k) / C(N, M) = ∏ j ∈ range k, (M - j) / (N - j)` whenever `k ≤ M ≤ N`. -/
lemma choose_sub_div_choose (N M k : ℕ) (hkM : k ≤ M) (hMN : M ≤ N) :
    ((N - k).choose (M - k) : ℝ) / (N.choose M : ℝ) =
    ∏ j ∈ Finset.range k, ((M - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ) := by
  induction k with
  | zero =>
    have hpos : (N.choose M : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hMN)).ne'
    simp [hpos]
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih (by omega)]
    have hstep_nat : (N - k) * (N - (k + 1)).choose (M - (k + 1)) =
        (M - k) * (N - k).choose (M - k) := by
      have h1 : N - k = (N - (k + 1)) + 1 := by omega
      have h2 : M - k = (M - (k + 1)) + 1 := by omega
      rw [h1, h2, Nat.add_one_mul_choose_eq, mul_comm]
    have hstep_real : ((N - k : ℕ) : ℝ) * ((N - (k + 1)).choose (M - (k + 1)) : ℝ) =
        ((M - k : ℕ) : ℝ) * ((N - k).choose (M - k) : ℝ) := by
      exact_mod_cast hstep_nat
    have hNk : ((N - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hCpos : (N.choose M : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hMN)).ne'
    field_simp [hNk, hCpos]
    linarith [hstep_real]

/-- Exact product factorization of `gnmRatio N M m s`:
`gnmRatio N M m s = (∏_{j < m - s} ((M-m-j)/(N-m-j)) / ((M-j)/(N-j))) * (∏_{j ∈ [m-s, m)} (N-j)/(M-j))`. -/
lemma gnmRatio_eq_prod (N M m s : ℕ) (hsm : s ≤ m) (h2mM : 2 * m ≤ M) (hMN : M ≤ N) :
    gnmRatio N M m s =
    (∏ j ∈ Finset.range (m - s),
      (((M - m - j : ℕ) : ℝ) * ((N - j : ℕ) : ℝ)) /
        (((N - m - j : ℕ) : ℝ) * ((M - j : ℕ) : ℝ))) *
    (∏ j ∈ Finset.Ico (m - s) m, ((N - j : ℕ) : ℝ) / ((M - j : ℕ) : ℝ)) := by
  have h1 := choose_sub_div_choose N M (2 * m - s) (by omega) hMN
  have h2 := choose_sub_div_choose N M m (by omega) hMN
  have hCpos : (N.choose M : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hMN)).ne'
  have hCm_pos : ((N - m).choose (M - m) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  have hrat : gnmRatio N M m s =
      (((N - (2 * m - s)).choose (M - (2 * m - s)) : ℝ) / (N.choose M : ℝ)) /
      ((((N - m).choose (M - m) : ℝ) / (N.choose M : ℝ)) ^ 2) := by
    unfold gnmRatio
    field_simp [hCpos, hCm_pos]
  rw [hrat, h1, h2]
  -- Split numerator product range (2*m - s) into range m and shifted range (m - s)
  have hsplit_num : ∏ j ∈ Finset.range (2 * m - s), ((M - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ) =
      (∏ j ∈ Finset.range m, ((M - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ)) *
      (∏ j ∈ Finset.range (m - s), ((M - m - j : ℕ) : ℝ) / ((N - m - j : ℕ) : ℝ)) := by
    have heq_len : 2 * m - s = m + (m - s) := by omega
    rw [heq_len, Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Nat.sub_add_eq, Nat.sub_add_eq]
  -- Split denominator product range m into range (m - s) and Ico (m - s) m
  have hsplit_den : ∏ j ∈ Finset.range m, ((M - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ) =
      (∏ j ∈ Finset.range (m - s), ((M - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ)) *
      (∏ j ∈ Finset.Ico (m - s) m, ((M - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ)) := by
    have hU : Finset.range (m - s) ∪ Finset.Ico (m - s) m = Finset.range m := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hD : Disjoint (Finset.range (m - s)) (Finset.Ico (m - s) m) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
    rw [← hU, Finset.prod_union hD]
  have hden_ne : (∏ j ∈ Finset.range m, ((M - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    rw [Finset.mem_range] at hj
    exact div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
  rw [hsplit_num, sq, mul_div_mul_left _ _ hden_ne, hsplit_den]
  have hquot1 : (∏ j ∈ Finset.range (m - s), ((M - m - j : ℕ) : ℝ) / ((N - m - j : ℕ) : ℝ)) /
      (∏ j ∈ Finset.range (m - s), ((M - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ)) =
      ∏ j ∈ Finset.range (m - s),
        (((M - m - j : ℕ) : ℝ) * ((N - j : ℕ) : ℝ)) /
          (((N - m - j : ℕ) : ℝ) * ((M - j : ℕ) : ℝ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [div_div_div_eq]
  have hquot2 : (1 : ℝ) / (∏ j ∈ Finset.Ico (m - s) m, ((M - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ)) =
      ∏ j ∈ Finset.Ico (m - s) m, ((N - j : ℕ) : ℝ) / ((M - j : ℕ) : ℝ) := by
    rw [one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ => inv_div _ _
  calc (∏ j ∈ Finset.range (m - s), ((M - m - j : ℕ) : ℝ) / ((N - m - j : ℕ) : ℝ)) /
      ((∏ j ∈ Finset.range (m - s), ((M - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ)) *
       (∏ j ∈ Finset.Ico (m - s) m, ((M - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ)))
      = ((∏ j ∈ Finset.range (m - s), ((M - m - j : ℕ) : ℝ) / ((N - m - j : ℕ) : ℝ)) /
          (∏ j ∈ Finset.range (m - s), ((M - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ))) *
        ((1 : ℝ) / (∏ j ∈ Finset.Ico (m - s) m, ((M - j : ℕ) : ℝ) / ((N - j : ℕ) : ℝ))) := by
        ring
    _ = _ := by rw [hquot1, hquot2]

/-- **All-`s` Upper Bound on `gnmRatio`**:
For EVERY `0 ≤ s ≤ m` (with `2 * m ≤ M ≤ N` and `m < M`),
`gnmRatio N M m s ≤ (((N - m : ℕ) : ℝ) / ((M - m : ℕ) : ℝ)) ^ s`. -/
theorem gnmRatio_le_inv_pow (N M m s : ℕ) (hsm : s ≤ m) (h2mM : 2 * m ≤ M)
    (hmM : m < M) (hMN : M ≤ N) :
    gnmRatio N M m s ≤ (((N - m : ℕ) : ℝ) / ((M - m : ℕ) : ℝ)) ^ s := by
  rw [gnmRatio_eq_prod N M m s hsm h2mM hMN]
  have hp1_nonneg : 0 ≤ ((N - m : ℕ) : ℝ) / ((M - m : ℕ) : ℝ) := by positivity
  -- First product ≤ 1
  have hprod1 : ∏ j ∈ Finset.range (m - s),
      (((M - m - j : ℕ) : ℝ) * ((N - j : ℕ) : ℝ)) /
        (((N - m - j : ℕ) : ℝ) * ((M - j : ℕ) : ℝ)) ≤ 1 := by
    refine Finset.prod_le_one (fun j _ => by positivity) fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hden_pos : (0 : ℝ) < ((N - m - j : ℕ) : ℝ) * ((M - j : ℕ) : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    rw [div_le_one hden_pos]
    have hM : ((M - m - j : ℕ) : ℝ) = (M : ℝ) - (m : ℝ) - (j : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have hN : ((N - m - j : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) - (j : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    have hMj : ((M - j : ℕ) : ℝ) = (M : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
    have hNj : ((N - j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
    rw [hM, hN, hMj, hNj]
    have hMN_r : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMN
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  -- Second product ≤ ((N - m) / (M - m)) ^ s
  have hprod2 : ∏ j ∈ Finset.Ico (m - s) m, ((N - j : ℕ) : ℝ) / ((M - j : ℕ) : ℝ) ≤
      (((N - m : ℕ) : ℝ) / ((M - m : ℕ) : ℝ)) ^ s := by
    have hcard : (Finset.Ico (m - s) m).card = s := by rw [Nat.card_Ico]; omega
    calc ∏ j ∈ Finset.Ico (m - s) m, ((N - j : ℕ) : ℝ) / ((M - j : ℕ) : ℝ)
        ≤ ∏ _j ∈ Finset.Ico (m - s) m, ((N - m : ℕ) : ℝ) / ((M - m : ℕ) : ℝ) := by
          refine Finset.prod_le_prod (fun j _ => by positivity) fun j hj => ?_
          rw [Finset.mem_Ico] at hj
          have hMj_pos : (0 : ℝ) < ((M - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hMm_pos : (0 : ℝ) < ((M - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [div_le_div_iff₀ hMj_pos hMm_pos]
          have hNj : ((N - j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
          have hMj : ((M - j : ℕ) : ℝ) = (M : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
          have hNm : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
          have hMm : ((M - m : ℕ) : ℝ) = (M : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
          rw [hNj, hMj, hNm, hMm]
          have hMN_r : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMN
          have hjm_r : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
          nlinarith
      _ = (((N - m : ℕ) : ℝ) / ((M - m : ℕ) : ℝ)) ^ s := by
          rw [Finset.prod_const, hcard]
  calc _ ≤ 1 * (((N - m : ℕ) : ℝ) / ((M - m : ℕ) : ℝ)) ^ s :=
        mul_le_mul hprod1 hprod2 (Finset.prod_nonneg fun _ _ => by positivity) zero_le_one
    _ = (((N - m : ℕ) : ℝ) / ((M - m : ℕ) : ℝ)) ^ s := one_mul _

/-- **Exponential-Cancellation Upper Bound on `gnmRatio`**:
For EVERY `0 ≤ s ≤ m` (with `2 * m ≤ M ≤ N` and `m < M` and `0 < M`),
`gnmRatio N M m s ≤ exp (- (m^2 * (N - M)) / (N * M)) * (exp (m * (N - M) / (N * M)) * ((N - m) / (M - m))) ^ s`. -/
theorem gnmRatio_le_exp_mul_pow (N M m s : ℕ) (hsm : s ≤ m) (h2mM : 2 * m ≤ M)
    (hmM : m < M) (hMN : M ≤ N) :
    let δ : ℝ := ((m : ℝ) * ((N - M : ℕ) : ℝ)) / ((N : ℝ) * (M : ℝ))
    gnmRatio N M m s ≤
    Real.exp (- (m : ℝ) * δ) *
      (Real.exp δ * (((N - m : ℕ) : ℝ) / ((M - m : ℕ) : ℝ))) ^ s := by
  intro δ
  rw [gnmRatio_eq_prod N M m s hsm h2mM hMN]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNM_pos : (0 : ℝ) < (N : ℝ) * (M : ℝ) := mul_pos hN_pos hM_pos
  -- Each factor in the first product is ≤ 1 - δ ≤ exp (-δ)
  have hprod1 : ∏ j ∈ Finset.range (m - s),
      (((M - m - j : ℕ) : ℝ) * ((N - j : ℕ) : ℝ)) /
        (((N - m - j : ℕ) : ℝ) * ((M - j : ℕ) : ℝ)) ≤
      Real.exp (- ((m - s : ℕ) : ℝ) * δ) := by
    calc ∏ j ∈ Finset.range (m - s),
          (((M - m - j : ℕ) : ℝ) * ((N - j : ℕ) : ℝ)) /
            (((N - m - j : ℕ) : ℝ) * ((M - j : ℕ) : ℝ))
        ≤ ∏ _j ∈ Finset.range (m - s), Real.exp (-δ) := by
          refine Finset.prod_le_prod (fun j _ => by positivity) fun j hj => ?_
          rw [Finset.mem_range] at hj
          have hden_pos : (0 : ℝ) < ((N - m - j : ℕ) : ℝ) * ((M - j : ℕ) : ℝ) :=
            mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
          have hden_le : ((N - m - j : ℕ) : ℝ) * ((M - j : ℕ) : ℝ) ≤ (N : ℝ) * (M : ℝ) := by
            refine mul_le_mul ?_ ?_ (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            · exact Nat.cast_le.mpr (by omega)
            · exact Nat.cast_le.mpr (by omega)
          have hM : ((M - m - j : ℕ) : ℝ) = (M : ℝ) - (m : ℝ) - (j : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          have hN : ((N - m - j : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) - (j : ℝ) := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          have hMj : ((M - j : ℕ) : ℝ) = (M : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
          have hNj : ((N - j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
          have hNM_sub : ((N - M : ℕ) : ℝ) = (N : ℝ) - (M : ℝ) := Nat.cast_sub hMN
          have hexact : (((M - m - j : ℕ) : ℝ) * ((N - j : ℕ) : ℝ)) /
              (((N - m - j : ℕ) : ℝ) * ((M - j : ℕ) : ℝ)) =
              1 - ((m : ℝ) * ((N - M : ℕ) : ℝ)) /
                (((N - m - j : ℕ) : ℝ) * ((M - j : ℕ) : ℝ)) := by
            rw [eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq hden_pos.ne']
            rw [hM, hN, hMj, hNj, hNM_sub]
            ring
          rw [hexact]
          have hle_1_sub : 1 - ((m : ℝ) * ((N - M : ℕ) : ℝ)) /
              (((N - m - j : ℕ) : ℝ) * ((M - j : ℕ) : ℝ)) ≤ 1 - δ := by
            apply sub_le_sub_left
            exact div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
              hden_pos hden_le
          exact hle_1_sub.trans (by linarith [Real.add_one_le_exp (-δ)])
      _ = (Real.exp (-δ)) ^ (m - s) := by rw [Finset.prod_const, Finset.card_range]
      _ = Real.exp (- ((m - s : ℕ) : ℝ) * δ) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  -- Second product ≤ ((N - m) / (M - m)) ^ s (same as in gnmRatio_le_inv_pow)
  have hprod2 : ∏ j ∈ Finset.Ico (m - s) m, ((N - j : ℕ) : ℝ) / ((M - j : ℕ) : ℝ) ≤
      (((N - m : ℕ) : ℝ) / ((M - m : ℕ) : ℝ)) ^ s := by
    have hcard : (Finset.Ico (m - s) m).card = s := by rw [Nat.card_Ico]; omega
    calc ∏ j ∈ Finset.Ico (m - s) m, ((N - j : ℕ) : ℝ) / ((M - j : ℕ) : ℝ)
        ≤ ∏ _j ∈ Finset.Ico (m - s) m, ((N - m : ℕ) : ℝ) / ((M - m : ℕ) : ℝ) := by
          refine Finset.prod_le_prod (fun j _ => by positivity) fun j hj => ?_
          rw [Finset.mem_Ico] at hj
          have hMj_pos : (0 : ℝ) < ((M - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hMm_pos : (0 : ℝ) < ((M - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [div_le_div_iff₀ hMj_pos hMm_pos]
          have hNj : ((N - j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
          have hMj : ((M - j : ℕ) : ℝ) = (M : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
          have hNm : ((N - m : ℕ) : ℝ) = (N : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
          have hMm : ((M - m : ℕ) : ℝ) = (M : ℝ) - (m : ℝ) := Nat.cast_sub (by omega)
          rw [hNj, hMj, hNm, hMm]
          have hMN_r : (M : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hMN
          have hjm_r : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
          nlinarith
      _ = (((N - m : ℕ) : ℝ) / ((M - m : ℕ) : ℝ)) ^ s := by
          rw [Finset.prod_const, hcard]
  have hexp_split : Real.exp (- ((m - s : ℕ) : ℝ) * δ) =
      Real.exp (- (m : ℝ) * δ) * (Real.exp δ) ^ s := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub hsm]
    congr 1; ring
  calc _ ≤ Real.exp (- ((m - s : ℕ) : ℝ) * δ) * (((N - m : ℕ) : ℝ) / ((M - m : ℕ) : ℝ)) ^ s :=
        mul_le_mul hprod1 hprod2 (Finset.prod_nonneg fun _ _ => by positivity) (Real.exp_pos _).le
    _ = Real.exp (- (m : ℝ) * δ) *
          (Real.exp δ * (((N - m : ℕ) : ℝ) / ((M - m : ℕ) : ℝ))) ^ s := by
        rw [hexp_split, mul_pow]; ring

end RatioBounds

end

end HypercubeRandom
