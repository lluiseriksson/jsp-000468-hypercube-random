import HypercubeRandom.SecondMomentGnm
import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs

open scoped BigOperators Classical Finset unitInterval
open Finset SimpleGraph Filter Topology MeasureTheory

namespace HypercubeRandom

noncomputable section

/-!
# Exact Transfer from `G(2^d, M)` to `SimpleGraph.binomialRandom (Fin d → Bool) p`

We prove:
1. **Exact Disintegration (`binomialRandom_toReal_eq_sum_probGnm`)**:
   `(SimpleGraph.binomialRandom (QVert d) p S).toReal =
     ∑ M ∈ Finset.range (totalPairs d + 1),
       (totalPairs d).choose M * (p : ℝ)^M * (1 - p)^(totalPairs d - M) * probGnm d M (· ∈ S)`.
2. **Double-Counting Monotonicity (`probGnm_mono`)**:
   For any monotone graph property `P` (`G₁ ≤ G₂ → P G₁ → P G₂`), `M₁ ≤ M₂ ≤ totalPairs d`
   implies `probGnm d M₁ P ≤ probGnm d M₂ P`.
3. **Exact Binomial Chebyshev Concentration (`binomial_lower_tail_le`)**:
   For `p ∈ [0, 1]`, `p₀ < p`, and `M₀ = ⌊p₀ * N⌋`,
   `∑ M ∈ Finset.range M₀, N.choose M * p^M * (1 - p)^(N - M) ≤ p * (1 - p) / ((p - p₀)^2 * N)`.
4. **Main Transfer Theorem (`tendsto_binomialRandom_hypercube_one`)**:
   For every `p : unitInterval` with `(1 : ℝ) / 4 < p`,
   `Tendsto (fun d : ℕ => SimpleGraph.binomialRandom (Fin d → Bool) p {G | (hypercube d).IsContained G}) atTop (nhds 1)`.
-/

section Disintegration

lemma measurableSet_singleton_simpleGraph {V : Type*} [Fintype V] (G : SimpleGraph V) :
    MeasurableSet ({G} : Set (SimpleGraph V)) := by
  have heq : ({G} : Set (SimpleGraph V)) =
      ⋂ u : V, ⋂ v : V, {H : SimpleGraph V | H.Adj u v ↔ G.Adj u v} := by
    ext H
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro rfl _ _; exact Iff.rfl
    · intro h
      ext u v
      exact h u v
  rw [heq]
  refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_
  have h1 : Measurable (fun H : SimpleGraph V => H.Adj u v) :=
    (measurable_iff_adj.mp measurable_id) u v
  have h2 : MeasurableSet ({G.Adj u v} : Set Prop) := by
    by_cases h : G.Adj u v
    · have : ({G.Adj u v} : Set Prop) = {True} := by ext P; simp [h]
      rw [this]; exact MeasurableSet.singleton True
    · have : ({G.Adj u v} : Set Prop) = {False} := by ext P; simp [h]
      rw [this]; exact MeasurableSet.singleton False
  have hpre : {H : SimpleGraph V | H.Adj u v ↔ G.Adj u v} =
      (fun H : SimpleGraph V => H.Adj u v) ⁻¹' {G.Adj u v} := by
    ext H; simp
  rw [hpre]
  exact h1 h2

lemma ncard_edgeSet_eq_card_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← Set.ncard_coe_finset G.edgeFinset]
  congr 1
  ext e
  simp

lemma binomialRandom_toReal_eq_sum_probGnm (d : ℕ) (p : unitInterval)
    (S : Set (SimpleGraph (QVert d))) :
    (SimpleGraph.binomialRandom (QVert d) p S).toReal =
    ∑ M ∈ Finset.range (totalPairs d + 1),
      ((totalPairs d).choose M : ℝ) * (p : ℝ) ^ M * (1 - (p : ℝ)) ^ (totalPairs d - M) *
      probGnm d M (· ∈ S) := by
  let Sfin : Finset (SimpleGraph (QVert d)) := Finset.univ.filter fun G => G ∈ S
  have hS_eq : S = ⋃ G ∈ Sfin, ({G} : Set (SimpleGraph (QVert d))) := by
    ext G; simp [Sfin]
  have hdisj : (Sfin : Set (SimpleGraph (QVert d))).PairwiseDisjoint
      (fun G => ({G} : Set (SimpleGraph (QVert d)))) := by
    intro G₁ _ G₂ _ hne
    exact Set.disjoint_singleton.mpr hne
  have hmeas_sum : SimpleGraph.binomialRandom (QVert d) p S =
      ∑ G ∈ Sfin, SimpleGraph.binomialRandom (QVert d) p {G} := by
    conv_lhs => rw [hS_eq]
    exact MeasureTheory.measure_biUnion_finset hdisj (fun G _ => measurableSet_singleton_simpleGraph G)
  have hne_top : ∀ G ∈ Sfin, SimpleGraph.binomialRandom (QVert d) p {G} ≠ ⊤ :=
    fun G _ => measure_ne_top _ _
  rw [hmeas_sum, ENNReal.toReal_sum hne_top]
  -- Evaluate each singleton weight in ℝ
  have hsingle : ∀ G : SimpleGraph (QVert d),
      (SimpleGraph.binomialRandom (QVert d) p {G}).toReal =
      (p : ℝ) ^ G.edgeFinset.card * (1 - (p : ℝ)) ^ (totalPairs d - G.edgeFinset.card) := by
    intro G
    rw [SimpleGraph.binomialRandom_singleton, ncard_edgeSet_eq_card_edgeFinset]
    have hcard : Nat.card (QVert d) = Fintype.card (QVert d) := Nat.card_eq_fintype_card
    rw [hcard, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
      ENNReal.coe_toReal, ENNReal.coe_toReal]
    simp [totalPairs, unitInterval.coe_symm_eq]
  rw [Finset.sum_congr rfl fun G _ => hsingle G]
  -- Group G ∈ Sfin by M = G.edgeFinset.card ∈ Finset.range (totalPairs d + 1)
  have hmaps : ∀ G ∈ Sfin, G.edgeFinset.card ∈ Finset.range (totalPairs d + 1) := by
    intro G _
    rw [Finset.mem_range]
    have hle : G.edgeFinset.card ≤ totalPairs d := by
      rw [← card_edgeFinset_top_qvert d]
      exact Finset.card_le_card (edgeFinset_subset_top G)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [Finset.mem_range] at hM
  have hfib_eq : Sfin.filter (fun G => G.edgeFinset.card = M) =
      (gnmGraphs d M).filter (· ∈ S) := by
    ext G; simp only [Sfin, gnmGraphs, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [hfib_eq]
  have hconst : ∑ G ∈ (gnmGraphs d M).filter (· ∈ S),
        (p : ℝ) ^ G.edgeFinset.card * (1 - (p : ℝ)) ^ (totalPairs d - G.edgeFinset.card) =
      (((gnmGraphs d M).filter (· ∈ S)).card : ℝ) *
        ((p : ℝ) ^ M * (1 - (p : ℝ)) ^ (totalPairs d - M)) := by
    have hcongr : ∀ G ∈ (gnmGraphs d M).filter (· ∈ S),
        (p : ℝ) ^ G.edgeFinset.card * (1 - (p : ℝ)) ^ (totalPairs d - G.edgeFinset.card) =
        (p : ℝ) ^ M * (1 - (p : ℝ)) ^ (totalPairs d - M) := by
      intro G hG
      have hcard := (Finset.mem_filter.mp (Finset.mem_filter.mp hG).1).2
      rw [hcard]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hconst, probGnm, card_gnmGraphs]
  set A : ℝ := ((totalPairs d).choose M : ℝ)
  set K : ℝ := (((gnmGraphs d M).filter (· ∈ S)).card : ℝ)
  set P : ℝ := (p : ℝ) ^ M
  set Q : ℝ := (1 - (p : ℝ)) ^ (totalPairs d - M)
  have hCpos : A ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  field_simp [hCpos]

end Disintegration

section Monotonicity

/-- One-step double-counting monotonicity of `probGnm` for increasing graph properties. -/
lemma probGnm_mono_step (d M : ℕ) (hM : M < totalPairs d)
    {P : SimpleGraph (QVert d) → Prop} (hP : ∀ G₁ G₂, G₁ ≤ G₂ → P G₁ → P G₂) :
    probGnm d M P ≤ probGnm d (M + 1) P := by
  let A := (gnmGraphs d M).filter P
  let B := (gnmGraphs d (M + 1)).filter P
  -- Double-count pairs (G₁, G₂) ∈ A ×ˢ B with G₁ ≤ G₂
  let E_pairs := (A ×ˢ B).filter fun p => p.1 ≤ p.2
  -- Lower bound: every G₁ ∈ A has at least (N - M) extensions G₂ ∈ B with G₁ ≤ G₂
  have hlower : A.card * (totalPairs d - M) ≤ E_pairs.card := by
    have hfib : ∀ G₁ ∈ A, totalPairs d - M ≤ (E_pairs.filter fun p => p.1 = G₁).card := by
      intro G₁ hG₁
      have hG₁_M : G₁.edgeFinset.card = M := (Finset.mem_filter.mp (Finset.mem_filter.mp hG₁).1).2
      have hG₁_P : P G₁ := (Finset.mem_filter.mp hG₁).2
      let complE := (⊤ : SimpleGraph (QVert d)).edgeFinset \ G₁.edgeFinset
      have hcompl_card : complE.card = totalPairs d - M := by
        rw [Finset.card_sdiff_of_subset (edgeFinset_subset_top G₁), card_edgeFinset_top_qvert d, hG₁_M]
      rw [← hcompl_card]
      -- Inject complE into E_pairs.filter (p.1 = G₁) via e ↦ (G₁, fromEdgeSet (insert e G₁.edgeFinset))
      let addEdge (e : Sym2 (QVert d)) : SimpleGraph (QVert d) :=
        SimpleGraph.fromEdgeSet ((insert e G₁.edgeFinset : Finset (Sym2 (QVert d))) : Set (Sym2 (QVert d)))
      have hsub_top : ∀ e ∈ complE, insert e G₁.edgeFinset ⊆ (⊤ : SimpleGraph (QVert d)).edgeFinset := by
        intro e he
        exact Finset.insert_subset (Finset.mem_sdiff.mp he).1 (edgeFinset_subset_top G₁)
      have hadd_edgeFinset : ∀ e ∈ complE, ∀ {inst : Fintype (addEdge e).edgeSet},
          @SimpleGraph.edgeFinset _ (addEdge e) inst = insert e G₁.edgeFinset :=
        fun e he {_} => edgeFinset_fromEdgeSet_of_subset_top (hsub_top e he)
      have hle_img : (complE.image fun e => (G₁, addEdge e)).card ≤
          (E_pairs.filter fun p => p.1 = G₁).card := by
        apply Finset.card_le_card
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
        have he_not : e ∉ G₁.edgeFinset := (Finset.mem_sdiff.mp he).2
        have hG₁_le : G₁ ≤ addEdge e := by
          intro u v huv
          have hmem : s(u, v) ∈ (addEdge e).edgeFinset := by
            rw [hadd_edgeFinset e he]
            exact Finset.mem_insert_of_mem (mem_edgeFinset.mpr huv)
          exact mem_edgeFinset.mp hmem
        have hadd_card : ∀ {inst : Fintype (addEdge e).edgeSet},
            (@SimpleGraph.edgeFinset _ (addEdge e) inst).card = M + 1 := by
          intro inst
          rw [hadd_edgeFinset e he, Finset.card_insert_of_notMem he_not, hG₁_M]
        rw [Finset.mem_filter]
        refine ⟨?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hG₁, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadd_card⟩,
          hP G₁ (addEdge e) hG₁_le hG₁_P⟩⟩, hG₁_le⟩
      have hinj : Set.InjOn (fun e => (G₁, addEdge e)) (complE : Set (Sym2 (QVert d))) := by
        intro e₁ he₁ e₂ he₂ heq
        have hGeq : addEdge e₁ = addEdge e₂ := congrArg Prod.snd heq
        have h1 : (addEdge e₁).edgeSet = ((insert e₁ G₁.edgeFinset : Finset (Sym2 (QVert d))) : Set (Sym2 (QVert d))) := by
          rw [← @SimpleGraph.coe_edgeFinset _ (addEdge e₁) (addEdge e₁).fintypeEdgeSet, hadd_edgeFinset e₁ he₁]
        have h2 : (addEdge e₂).edgeSet = ((insert e₂ G₁.edgeFinset : Finset (Sym2 (QVert d))) : Set (Sym2 (QVert d))) := by
          rw [← @SimpleGraph.coe_edgeFinset _ (addEdge e₂) (addEdge e₂).fintypeEdgeSet, hadd_edgeFinset e₂ he₂]
        have hEeq_set : ((insert e₁ G₁.edgeFinset : Finset (Sym2 (QVert d))) : Set (Sym2 (QVert d))) =
            ((insert e₂ G₁.edgeFinset : Finset (Sym2 (QVert d))) : Set (Sym2 (QVert d))) := by
          rw [← h1, ← h2, hGeq]
        have hEeq : insert e₁ G₁.edgeFinset = insert e₂ G₁.edgeFinset := Finset.coe_injective hEeq_set
        have he₁_not : e₁ ∉ G₁.edgeFinset := (Finset.mem_sdiff.mp he₁).2
        have hmem : e₁ ∈ insert e₂ G₁.edgeFinset := by rw [← hEeq]; exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hmem with rfl | hcontra
        · rfl
        · exact absurd hcontra he₁_not
      rw [← Finset.card_image_of_injOn hinj]
      exact hle_img
    calc A.card * (totalPairs d - M)
        = ∑ _G₁ ∈ A, (totalPairs d - M) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ G₁ ∈ A, (E_pairs.filter fun p => p.1 = G₁).card := Finset.sum_le_sum hfib
      _ = E_pairs.card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext p
            simp only [Finset.mem_biUnion, Finset.mem_filter]
            constructor
            · rintro ⟨_, _, hp, _⟩; exact hp
            · intro hp
              have h1 : p.1 ∈ A := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
              exact ⟨p.1, h1, hp, rfl⟩
          · intro x _ y _ hxy
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]; intro p h1 h2
            rw [Finset.mem_filter] at h1 h2
            exact hxy (h1.2.symm.trans h2.2)
  -- Upper bound: every G₂ ∈ B has at most (M + 1) subgraphs G₁ ∈ A with G₁ ≤ G₂
  have hupper : E_pairs.card ≤ B.card * (M + 1) := by
    have hfib : ∀ G₂ ∈ B, (E_pairs.filter fun p => p.2 = G₂).card ≤ M + 1 := by
      intro G₂ hG₂
      have hG₂_M : G₂.edgeFinset.card = M + 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hG₂).1).2
      rw [← hG₂_M]
      -- Each G₁ ≤ G₂ with |E(G₁)| = M has E(G₂) \ E(G₁) = {e} for a unique e ∈ G₂.edgeFinset
      let delEdge (e : Sym2 (QVert d)) : SimpleGraph (QVert d) :=
        SimpleGraph.fromEdgeSet ((G₂.edgeFinset.erase e : Finset (Sym2 (QVert d))) : Set (Sym2 (QVert d)))
      have hsub : E_pairs.filter (fun p => p.2 = G₂) ⊆
          G₂.edgeFinset.image (fun e => (delEdge e, G₂)) := by
        intro p hp
        rw [Finset.mem_filter] at hp
        rcases p with ⟨G₁, G₂'⟩
        rcases hp with ⟨hpE, hEq⟩
        dsimp only at hEq
        rw [hEq] at hpE ⊢
        rw [Finset.mem_filter, Finset.mem_product] at hpE
        have hG₁_M : G₁.edgeFinset.card = M :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hpE.1.1).1).2
        have hG₁_sub : G₁.edgeFinset ⊆ G₂.edgeFinset := fun e he =>
          mem_edgeFinset.mpr (SimpleGraph.edgeSet_mono hpE.2 (mem_edgeFinset.mp he))
        have hdiff_card : (G₂.edgeFinset \ G₁.edgeFinset).card = 1 := by
          rw [Finset.card_sdiff_of_subset hG₁_sub, hG₂_M, hG₁_M]; omega
        obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hdiff_card
        have he_mem : e ∈ G₂.edgeFinset \ G₁.edgeFinset := by rw [he_eq]; exact Finset.mem_singleton_self e
        rw [Finset.mem_image]
        refine ⟨e, (Finset.mem_sdiff.mp he_mem).1, ?_⟩
        ext1
        · apply SimpleGraph.edgeFinset_inj.mp
          have hsub_top : G₂.edgeFinset.erase e ⊆ (⊤ : SimpleGraph (QVert d)).edgeFinset :=
            (Finset.erase_subset e _).trans (edgeFinset_subset_top G₂)
          rw [edgeFinset_fromEdgeSet_of_subset_top hsub_top]
          ext x
          rw [Finset.mem_erase]
          constructor
          · rintro ⟨hxne, hx2⟩
            by_contra hx1
            have hx_diff : x ∈ G₂.edgeFinset \ G₁.edgeFinset := Finset.mem_sdiff.mpr ⟨hx2, hx1⟩
            rw [he_eq, Finset.mem_singleton] at hx_diff
            exact hxne hx_diff
          · intro hx1
            refine ⟨fun hxe => (Finset.mem_sdiff.mp he_mem).2 (hxe ▸ hx1), hG₁_sub hx1⟩
        · rfl
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    calc E_pairs.card
        = ∑ G₂ ∈ B, (E_pairs.filter fun p => p.2 = G₂).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext p
            simp only [Finset.mem_biUnion, Finset.mem_filter]
            constructor
            · intro hp
              have h2 : p.2 ∈ B := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
              exact ⟨p.2, h2, hp, rfl⟩
            · rintro ⟨_, _, hp, _⟩; exact hp
          · intro x _ y _ hxy
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]; intro p h1 h2
            rw [Finset.mem_filter] at h1 h2
            exact hxy (h1.2.symm.trans h2.2)
      _ ≤ ∑ _G₂ ∈ B, (M + 1) := Finset.sum_le_sum hfib
      _ = B.card * (M + 1) := by rw [Finset.sum_const, smul_eq_mul]
  -- Combine with C(N, M) * (N - M) = C(N, M + 1) * (M + 1)
  have hcomb : A.card * (totalPairs d - M) ≤ B.card * (M + 1) := hlower.trans hupper
  have hbin : (totalPairs d).choose M * (totalPairs d - M) =
      (totalPairs d).choose (M + 1) * (M + 1) := by
    have h1 := Nat.choose_succ_right_eq (totalPairs d) M
    linarith
  have hC1_pos : (0 : ℝ) < ((totalPairs d).choose M : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hC2_pos : (0 : ℝ) < ((totalPairs d).choose (M + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hNM_pos : (0 : ℝ) < ((totalPairs d - M : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM1_pos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  simp only [probGnm, card_gnmGraphs]
  change (A.card : ℝ) / ((totalPairs d).choose M : ℝ) ≤
    (B.card : ℝ) / ((totalPairs d).choose (M + 1) : ℝ)
  rw [div_le_div_iff₀ hC1_pos hC2_pos]
  have hcomb_r : (A.card : ℝ) * ((totalPairs d - M : ℕ) : ℝ) ≤ (B.card : ℝ) * ((M + 1 : ℕ) : ℝ) := by
    exact_mod_cast hcomb
  have hbin_r : ((totalPairs d).choose M : ℝ) * ((totalPairs d - M : ℕ) : ℝ) =
      ((totalPairs d).choose (M + 1) : ℝ) * ((M + 1 : ℕ) : ℝ) := by
    exact_mod_cast hbin
  have hmul := mul_le_mul_of_nonneg_right hcomb_r (Nat.cast_nonneg ((totalPairs d).choose (M + 1)))
  have hident : (A.card : ℝ) * ((totalPairs d).choose (M + 1) : ℝ) * ((totalPairs d - M : ℕ) : ℝ) ≤
      (B.card : ℝ) * ((totalPairs d).choose M : ℝ) * ((totalPairs d - M : ℕ) : ℝ) := by
    nlinarith [hcomb_r, hbin_r]
  exact le_of_mul_le_mul_right hident hNM_pos

lemma probGnm_mono (d : ℕ) {M₁ M₂ : ℕ} (h12 : M₁ ≤ M₂) (h2 : M₂ ≤ totalPairs d)
    {P : SimpleGraph (QVert d) → Prop} (hP : ∀ G₁ G₂, G₁ ≤ G₂ → P G₁ → P G₂) :
    probGnm d M₁ P ≤ probGnm d M₂ P := by
  induction M₂ with
  | zero =>
    have : M₁ = 0 := by omega
    subst this; exact le_refl _
  | succ M₂ ih =>
    by_cases heq : M₁ = M₂ + 1
    · subst heq; exact le_refl _
    · exact (ih (by omega) (by omega)).trans (probGnm_mono_step d M₂ (by omega) hP)

end Monotonicity

section BinomialChebyshev

/-- Exact sum of binomial probabilities equals `1`. -/
lemma sum_binomial_eq_one (N : ℕ) (p : ℝ) :
    ∑ M ∈ Finset.range (N + 1), (N.choose M : ℝ) * p ^ M * (1 - p) ^ (N - M) = 1 := by
  have h := add_pow p (1 - p) N
  rw [add_sub_cancel, one_pow] at h
  exact (Finset.sum_congr rfl fun M _ => by ring).trans h.symm

/-- Exact first moment of `Bin(N, p)` equals `N * p`. -/
lemma sum_binomial_mean (N : ℕ) (p : ℝ) :
    ∑ M ∈ Finset.range (N + 1), (M : ℝ) * ((N.choose M : ℝ) * p ^ M * (1 - p) ^ (N - M)) =
    (N : ℝ) * p := by
  cases N with
  | zero => simp
  | succ N =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ M ∈ Finset.range (N + 1),
        ((M + 1 : ℕ) : ℝ) * (((N + 1).choose (M + 1) : ℝ) * p ^ (M + 1) * (1 - p) ^ (N + 1 - (M + 1))) =
        ((N + 1 : ℕ) : ℝ) * p * ((N.choose M : ℝ) * p ^ M * (1 - p) ^ (N - M)) := by
      intro M _
      have hbin : ((M + 1 : ℕ) : ℝ) * ((N + 1).choose (M + 1) : ℝ) =
          ((N + 1 : ℕ) : ℝ) * (N.choose M : ℝ) := by
        have hnat : (N + 1) * N.choose M = (N + 1).choose (M + 1) * (M + 1) :=
          Nat.add_one_mul_choose_eq N M
        have hcast : ((N + 1 : ℕ) : ℝ) * (N.choose M : ℝ) =
            ((N + 1).choose (M + 1) : ℝ) * ((M + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      rw [Nat.add_sub_add_right, pow_succ]
      calc ((M + 1 : ℕ) : ℝ) * (((N + 1).choose (M + 1) : ℝ) * (p ^ M * p) * (1 - p) ^ (N - M))
          = (((M + 1 : ℕ) : ℝ) * ((N + 1).choose (M + 1) : ℝ)) * p ^ M * p * (1 - p) ^ (N - M) := by ring
        _ = (((N + 1 : ℕ) : ℝ) * (N.choose M : ℝ)) * p ^ M * p * (1 - p) ^ (N - M) := by rw [hbin]
        _ = _ := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binomial_eq_one, mul_one]

/-- Exact falling second moment `E[M(M - 1)]` of `Bin(N, p)` equals `N (N - 1) p^2`. -/
lemma sum_binomial_second_falling (N : ℕ) (p : ℝ) :
    ∑ M ∈ Finset.range (N + 1),
        (M : ℝ) * ((M : ℝ) - 1) * ((N.choose M : ℝ) * p ^ M * (1 - p) ^ (N - M)) =
    (N : ℝ) * ((N : ℝ) - 1) * p ^ 2 := by
  cases N with
  | zero => simp
  | succ N =>
    cases N with
    | zero => simp [Finset.sum_range_succ]
    | succ N =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      simp only [zero_add, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, sub_self, mul_zero]
      have hterm : ∀ M ∈ Finset.range (N + 1),
          ((M + 2 : ℕ) : ℝ) * (((M + 2 : ℕ) : ℝ) - 1) *
            (((N + 2).choose (M + 2) : ℝ) * p ^ (M + 2) * (1 - p) ^ (N + 2 - (M + 2))) =
          ((N + 2 : ℕ) : ℝ) * (((N + 2 : ℕ) : ℝ) - 1) * p ^ 2 *
            ((N.choose M : ℝ) * p ^ M * (1 - p) ^ (N - M)) := by
        intro M _
        have hbin1 : (N + 2) * (N + 1).choose (M + 1) = (N + 2).choose (M + 2) * (M + 2) :=
          Nat.add_one_mul_choose_eq (N + 1) (M + 1)
        have hbin2 : (N + 1) * N.choose M = (N + 1).choose (M + 1) * (M + 1) :=
          Nat.add_one_mul_choose_eq N M
        have hbin : ((M + 2 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) * ((N + 2).choose (M + 2) : ℝ) =
            ((N + 2 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) * (N.choose M : ℝ) := by
          have hnat : (M + 2) * (M + 1) * (N + 2).choose (M + 2) = (N + 2) * (N + 1) * N.choose M := by
            calc (M + 2) * (M + 1) * (N + 2).choose (M + 2)
                = (M + 1) * ((N + 2).choose (M + 2) * (M + 2)) := by ring
              _ = (M + 1) * ((N + 2) * (N + 1).choose (M + 1)) := by rw [← hbin1]
              _ = (N + 2) * ((N + 1).choose (M + 1) * (M + 1)) := by ring
              _ = (N + 2) * ((N + 1) * N.choose M) := by rw [← hbin2]
              _ = (N + 2) * (N + 1) * N.choose M := by ring
          exact_mod_cast hnat
        have hsubM : ((M + 2 : ℕ) : ℝ) - 1 = ((M + 1 : ℕ) : ℝ) := by push_cast; ring
        have hsubN : ((N + 2 : ℕ) : ℝ) - 1 = ((N + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hsubM, hsubN, Nat.add_sub_add_right, pow_add]
        calc ((M + 2 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) *
              (((N + 2).choose (M + 2) : ℝ) * (p ^ M * p ^ 2) * (1 - p) ^ (N - M))
            = (((M + 2 : ℕ) : ℝ) * ((M + 1 : ℕ) : ℝ) * ((N + 2).choose (M + 2) : ℝ)) *
                p ^ M * p ^ 2 * (1 - p) ^ (N - M) := by ring
          _ = (((N + 2 : ℕ) : ℝ) * ((N + 1 : ℕ) : ℝ) * (N.choose M : ℝ)) *
                p ^ M * p ^ 2 * (1 - p) ^ (N - M) := by rw [hbin]
          _ = _ := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binomial_eq_one, mul_one]

/-- Exact variance of `Bin(N, p)` equals `N * p * (1 - p)`. -/
lemma sum_binomial_var (N : ℕ) (p : ℝ) :
    ∑ M ∈ Finset.range (N + 1),
        ((M : ℝ) - (N : ℝ) * p) ^ 2 * ((N.choose M : ℝ) * p ^ M * (1 - p) ^ (N - M)) =
    (N : ℝ) * p * (1 - p) := by
  have h1 := sum_binomial_eq_one N p
  have h2 := sum_binomial_mean N p
  have h3 := sum_binomial_second_falling N p
  have hexp : ∀ M ∈ Finset.range (N + 1),
      ((M : ℝ) - (N : ℝ) * p) ^ 2 * ((N.choose M : ℝ) * p ^ M * (1 - p) ^ (N - M)) =
      (M : ℝ) * ((M : ℝ) - 1) * ((N.choose M : ℝ) * p ^ M * (1 - p) ^ (N - M)) +
      (1 - 2 * (N : ℝ) * p) * ((M : ℝ) * ((N.choose M : ℝ) * p ^ M * (1 - p) ^ (N - M))) +
      ((N : ℝ) * p) ^ 2 * ((N.choose M : ℝ) * p ^ M * (1 - p) ^ (N - M)) := by
    intro M _; ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, h3, h2, h1]
  ring

/-- Chebyshev lower-tail bound for `Bin(N, p)` below `M₀ = ⌊p₀ * N⌋` (`p₀ < p`). -/
lemma binomial_lower_tail_le (N : ℕ) (hN : 1 ≤ N) {p p₀ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hp₀_nonneg : 0 ≤ p₀) (hlt : p₀ < p) :
    ∑ M ∈ Finset.range (Nat.floor (p₀ * (N : ℝ))),
        (N.choose M : ℝ) * p ^ M * (1 - p) ^ (N - M) ≤
    p * (1 - p) / ((p - p₀) ^ 2 * (N : ℝ)) := by
  let M₀ := Nat.floor (p₀ * (N : ℝ))
  have hM₀_le_N : M₀ ≤ N := by
    have h1 : (M₀ : ℝ) ≤ p₀ * (N : ℝ) := Nat.floor_le (by positivity)
    have h2 : p₀ * (N : ℝ) ≤ (N : ℝ) := by nlinarith
    exact_mod_cast h1.trans h2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgap_pos : 0 < (p - p₀) * (N : ℝ) := mul_pos (by linarith) hN_pos
  have hsq_pos : 0 < ((p - p₀) * (N : ℝ)) ^ 2 := sq_pos_of_pos hgap_pos
  have hsub : Finset.range M₀ ⊆ Finset.range (N + 1) := Finset.range_mono (by omega)
  have hwt_nonneg : ∀ M, 0 ≤ (N.choose M : ℝ) * p ^ M * (1 - p) ^ (N - M) := fun M =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)) (pow_nonneg (by linarith) _)
  have hcheb : ((p - p₀) * (N : ℝ)) ^ 2 *
      ∑ M ∈ Finset.range M₀, (N.choose M : ℝ) * p ^ M * (1 - p) ^ (N - M) ≤
      (N : ℝ) * p * (1 - p) := by
    rw [Finset.mul_sum, ← sum_binomial_var N p]
    calc ∑ M ∈ Finset.range M₀, ((p - p₀) * (N : ℝ)) ^ 2 * ((N.choose M : ℝ) * p ^ M * (1 - p) ^ (N - M))
        ≤ ∑ M ∈ Finset.range M₀, ((M : ℝ) - (N : ℝ) * p) ^ 2 * ((N.choose M : ℝ) * p ^ M * (1 - p) ^ (N - M)) := by
          refine Finset.sum_le_sum fun M hM => ?_
          refine mul_le_mul_of_nonneg_right ?_ (hwt_nonneg M)
          rw [Finset.mem_range] at hM
          have hM_le : (M : ℝ) ≤ p₀ * (N : ℝ) := by
            have h1 : (M : ℝ) ≤ (M₀ : ℝ) := Nat.cast_le.mpr hM.le
            exact h1.trans (Nat.floor_le (by positivity))
          have hdiff : (p - p₀) * (N : ℝ) ≤ (N : ℝ) * p - (M : ℝ) := by nlinarith
          have hsq : ((p - p₀) * (N : ℝ)) ^ 2 ≤ ((N : ℝ) * p - (M : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hgap_pos.le hdiff 2
          linarith [show ((N : ℝ) * p - (M : ℝ)) ^ 2 = ((M : ℝ) - (N : ℝ) * p) ^ 2 by ring]
      _ ≤ ∑ M ∈ Finset.range (N + 1),
            ((M : ℝ) - (N : ℝ) * p) ^ 2 * ((N.choose M : ℝ) * p ^ M * (1 - p) ^ (N - M)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun M _ _ => mul_nonneg (sq_nonneg _) (hwt_nonneg M)
  rw [le_div_iff₀ (by positivity)]
  have heq : ((p - p₀) * (N : ℝ)) ^ 2 = ((p - p₀) ^ 2 * (N : ℝ)) * (N : ℝ) := by ring
  rw [heq] at hcheb
  have hmul : (∑ M ∈ Finset.range M₀, (N.choose M : ℝ) * p ^ M * (1 - p) ^ (N - M)) *
      ((p - p₀) ^ 2 * (N : ℝ)) * (N : ℝ) ≤ (p * (1 - p)) * (N : ℝ) := by linarith
  exact le_of_mul_le_mul_right hmul hN_pos

end BinomialChebyshev

section MainTransfer

/-- **Main Transfer Theorem (Riordan 2000 for ALL `p > 1/4`)**:
For every `p : unitInterval` with `(1 : ℝ) / 4 < p`,
`SimpleGraph.binomialRandom (Fin d → Bool) p {G | (hypercube d).IsContained G} → 1` as `d → ∞`. -/
theorem tendsto_binomialRandom_hypercube_one (p : unitInterval) (hp : (1 : ℝ) / 4 < p) :
    Tendsto (fun d : ℕ =>
      SimpleGraph.binomialRandom (Fin d → Bool) p {G | (hypercube d).IsContained G})
      atTop (nhds 1) := by
  by_cases hp1 : (p : ℝ) = 1
  · -- Edge case p = 1: binomialRandom is dirac ⊤, and hypercube d ⊑ ⊤ always
    have hp_eq1 : p = 1 := Subtype.ext hp1
    subst hp_eq1
    have hconst : ∀ d : ℕ,
        SimpleGraph.binomialRandom (Fin d → Bool) 1 {G | (hypercube d).IsContained G} = 1 := by
      intro d
      rw [SimpleGraph.binomialRandom_one, Measure.dirac_apply' _ (by
        have hS : {G : SimpleGraph (Fin d → Bool) | (hypercube d).IsContained G} =
            ⋃ G ∈ (Finset.univ.filter fun G : SimpleGraph (Fin d → Bool) => (hypercube d).IsContained G), {G} := by
          ext G; simp
        rw [hS]
        exact Finset.measurableSet_biUnion _ fun G _ => measurableSet_singleton_simpleGraph G)]
      have htop : (hypercube d).IsContained (⊤ : SimpleGraph (Fin d → Bool)) :=
        SimpleGraph.IsContained.of_le le_top
      exact Set.indicator_of_mem htop (fun _ => (1 : ENNReal))
    exact tendsto_const_nhds.congr fun d => (hconst d).symm
  · -- Main case 1/4 < p < 1: transfer from G(2^d, M₀(d)) with p₀ = (1/4 + p)/2
    have hp_lt1 : (p : ℝ) < 1 := lt_of_le_of_ne p.2.2 hp1
    let p₀ : ℝ := (1 / 4 + (p : ℝ)) / 2
    have hp₀_gt : (1 : ℝ) / 4 < p₀ := by simp only [p₀]; linarith
    have hp₀_lt_p : p₀ < (p : ℝ) := by simp only [p₀]; linarith
    have hp₀_lt1 : p₀ < 1 := by linarith
    have hgnm := tendsto_probGnm_hypercube_one hp₀_gt hp₀_lt1
    -- Show toReal → 1 via squeeze theorem, then lift to ENNReal via ENNReal.tendsto_ofReal
    have hN_atTop : Tendsto (fun d : ℕ => (totalPairs d : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
      filter_upwards [eventually_ge_atTop 2] with d hd
      have hn_eq : Fintype.card (QVert d) = 2 ^ d := card_hypercube_verts d
      have h2N : 2 * totalPairs d = Fintype.card (QVert d) * (Fintype.card (QVert d) - 1) := by
        simp only [totalPairs, Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
      have hn_ge4 : 4 ≤ Fintype.card (QVert d) := by
        rw [hn_eq]; exact le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hd)
      have hd_le_n : d ≤ Fintype.card (QVert d) := by rw [hn_eq]; exact (Nat.lt_two_pow_self).le
      have hle : d ≤ totalPairs d := by
        have : 2 * d ≤ 2 * totalPairs d := by
          rw [h2N]
          calc 2 * d ≤ 2 * Fintype.card (QVert d) := Nat.mul_le_mul_left 2 hd_le_n
            _ ≤ (Fintype.card (QVert d) - 1) * Fintype.card (QVert d) := Nat.mul_le_mul_right _ (by omega)
            _ = Fintype.card (QVert d) * (Fintype.card (QVert d) - 1) := mul_comm _ _
        omega
      exact_mod_cast hle
    have htail_zero : Tendsto (fun d : ℕ =>
        (p : ℝ) * (1 - (p : ℝ)) / (((p : ℝ) - p₀) ^ 2 * (totalPairs d : ℝ))) atTop (nhds 0) := by
      have hconst : Tendsto (fun _ : ℕ => (p : ℝ) * (1 - (p : ℝ)) / ((p : ℝ) - p₀) ^ 2)
          atTop (nhds ((p : ℝ) * (1 - (p : ℝ)) / ((p : ℝ) - p₀) ^ 2)) := tendsto_const_nhds
      have hdiv := hconst.div_atTop hN_atTop
      refine hdiv.congr fun d => by rw [div_div]
    let lower (d : ℕ) : ℝ :=
      probGnm d (Nat.floor (p₀ * (totalPairs d : ℝ))) (fun G => (hypercube d).IsContained G) *
      (1 - (p : ℝ) * (1 - (p : ℝ)) / (((p : ℝ) - p₀) ^ 2 * (totalPairs d : ℝ)))
    have hlower_tendsto : Tendsto lower atTop (nhds 1) := by
      have h1 := hgnm.mul (by simpa using htail_zero.const_sub 1)
      simpa [lower] using h1
    have htoReal : Tendsto (fun d : ℕ =>
        (SimpleGraph.binomialRandom (Fin d → Bool) p {G | (hypercube d).IsContained G}).toReal)
        atTop (nhds 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_tendsto tendsto_const_nhds ?_ ?_
      · -- Eventually lower d ≤ (binomialRandom ...).toReal
        filter_upwards [eventually_ge_atTop 2] with d hd2
        rw [binomialRandom_toReal_eq_sum_probGnm]
        let N := totalPairs d
        let M₀ := Nat.floor (p₀ * (N : ℝ))
        have hn_ge4 : 4 ≤ Fintype.card (QVert d) := by
          rw [card_hypercube_verts]
          exact le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hd2)
        have hN_ge1 : 1 ≤ N := by
          have : 6 ≤ N := by
            have h2N : 2 * N = Fintype.card (QVert d) * (Fintype.card (QVert d) - 1) := by
              simp only [N, Nat.choose_two_right]
              exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
            have : 12 ≤ Fintype.card (QVert d) * (Fintype.card (QVert d) - 1) :=
              Nat.mul_le_mul hn_ge4 (show 3 ≤ Fintype.card (QVert d) - 1 by omega)
            omega
          omega
        have hM₀_le_N : M₀ ≤ N := by
          have h1 : (M₀ : ℝ) ≤ p₀ * (N : ℝ) := Nat.floor_le (by positivity)
          have h2 : p₀ * (N : ℝ) ≤ (N : ℝ) := by nlinarith
          exact_mod_cast h1.trans h2
        have hwt_nonneg : ∀ M, 0 ≤ (N.choose M : ℝ) * (p : ℝ) ^ M * (1 - (p : ℝ)) ^ (N - M) := fun M =>
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg p.2.1 _))
            (pow_nonneg (by linarith [p.2.2]) _)
        have hprob_nonneg : ∀ M, 0 ≤ probGnm d M (fun G => (hypercube d).IsContained G) := fun M =>
          div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hsub : Finset.Ico M₀ (N + 1) ⊆ Finset.range (N + 1) := by
          intro M hM; rw [Finset.mem_Ico] at hM; rw [Finset.mem_range]; exact hM.2
        have hsplit_binom : ∑ M ∈ Finset.Ico M₀ (N + 1),
              (N.choose M : ℝ) * (p : ℝ) ^ M * (1 - (p : ℝ)) ^ (N - M) =
            1 - ∑ M ∈ Finset.range M₀, (N.choose M : ℝ) * (p : ℝ) ^ M * (1 - (p : ℝ)) ^ (N - M) := by
          have hU : Finset.range M₀ ∪ Finset.Ico M₀ (N + 1) = Finset.range (N + 1) := by
            ext M; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
          have hD : Disjoint (Finset.range M₀) (Finset.Ico M₀ (N + 1)) := by
            rw [Finset.disjoint_left]; intro M h1 h2
            rw [Finset.mem_range] at h1; rw [Finset.mem_Ico] at h2; omega
          have hsum := sum_binomial_eq_one N (p : ℝ)
          rw [← hU, Finset.sum_union hD] at hsum
          linarith
        have htail_le := binomial_lower_tail_le N hN_ge1 p.2.1 p.2.2 (by linarith) hp₀_lt_p
        have hmono_P : ∀ G₁ G₂ : SimpleGraph (QVert d), G₁ ≤ G₂ →
            (hypercube d).IsContained G₁ → (hypercube d).IsContained G₂ :=
          fun _ _ hle hC => hC.mono_right hle
        calc lower d
            = probGnm d M₀ (fun G => (hypercube d).IsContained G) *
                (1 - (p : ℝ) * (1 - (p : ℝ)) / (((p : ℝ) - p₀) ^ 2 * (N : ℝ))) := rfl
          _ ≤ probGnm d M₀ (fun G => (hypercube d).IsContained G) *
                (1 - ∑ M ∈ Finset.range M₀, (N.choose M : ℝ) * (p : ℝ) ^ M * (1 - (p : ℝ)) ^ (N - M)) :=
              mul_le_mul_of_nonneg_left (by linarith) (hprob_nonneg M₀)
          _ = probGnm d M₀ (fun G => (hypercube d).IsContained G) *
                ∑ M ∈ Finset.Ico M₀ (N + 1), (N.choose M : ℝ) * (p : ℝ) ^ M * (1 - (p : ℝ)) ^ (N - M) := by
              rw [hsplit_binom]
          _ = ∑ M ∈ Finset.Ico M₀ (N + 1),
                (N.choose M : ℝ) * (p : ℝ) ^ M * (1 - (p : ℝ)) ^ (N - M) *
                probGnm d M₀ (fun G => (hypercube d).IsContained G) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun M _ => by ring
          _ ≤ ∑ M ∈ Finset.Ico M₀ (N + 1),
                (N.choose M : ℝ) * (p : ℝ) ^ M * (1 - (p : ℝ)) ^ (N - M) *
                probGnm d M (fun G => (hypercube d).IsContained G) := by
              refine Finset.sum_le_sum fun M hM => ?_
              rw [Finset.mem_Ico] at hM
              exact mul_le_mul_of_nonneg_left (probGnm_mono d hM.1 (by omega) hmono_P) (hwt_nonneg M)
          _ ≤ ∑ M ∈ Finset.range (N + 1),
                (N.choose M : ℝ) * (p : ℝ) ^ M * (1 - (p : ℝ)) ^ (N - M) *
                probGnm d M (fun G => (hypercube d).IsContained G) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun M _ _ =>
                mul_nonneg (hwt_nonneg M) (hprob_nonneg M)
      · -- Always (binomialRandom ...).toReal ≤ 1
        refine Eventually.of_forall fun d => ?_
        have hle1 : SimpleGraph.binomialRandom (Fin d → Bool) p {G | (hypercube d).IsContained G} ≤ 1 :=
          prob_le_one
        exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr hle1 |>.trans_eq
          ENNReal.toReal_one
    have hofReal := ENNReal.tendsto_ofReal htoReal
    rw [ENNReal.ofReal_one] at hofReal
    refine hofReal.congr fun d => ?_
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)

end MainTransfer

end

end HypercubeRandom
