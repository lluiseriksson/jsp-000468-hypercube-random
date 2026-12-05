import HypercubeRandom.GnmModel
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

open scoped BigOperators Classical Finset
open Finset SimpleGraph Filter Topology

namespace HypercubeRandom

noncomputable section

/-!
# Asymptotic Second Moment in `G(2^d, M)` for Every `p₀ > 1/4`

Using `HypercubeIso`, `ForestCount`, and `GnmModel`, we prove that for every fixed
`p₀ ∈ (1/4, 1)`, setting `M(d) = ⌊p₀ * C(2^d, 2)⌋`, the uniform random graph `G(2^d, M(d))`
contains a copy of the `d`-dimensional hypercube `Q_d` with probability tending to `1`
as `d → ∞` (Riordan 2000).

The second-moment sum `(1 / n!) ∑ σ, gnmRatio N M m |F(σ)|` splits cleanly at active
vertex count `v(σ) = d^4`:
- **Small regime (`v(σ) < d^4`)**: using `gnmRatio_le_exp_mul_pow`, binomial expansion over
  `F ⊆ F(σ)`, and the canonical disjoint decomposition `F = matchingPart F ⊔ nonMatchingPart F`,
  the matching sum is `≤ (1 + q d / n)^m ≤ exp ((d^2 / 2) q)` (canceling `exp (-m δ)` to `1 + o(1)`),
  while the non-matching factor is `≤ 1 + d^8 * (2 d^7 / 2^(d / 4))^3 → 1`.
- **Tail regime (`v(σ) ≥ d^4`)**: using `gnmRatio_le_inv_pow`, `card_edges_le_component_iso`,
  and `card_perms_with_vc_le`, every `(v, c)` term satisfies
  `term(v, c) ≤ n^2 * (C₀ d^3 / c)^c * (2 e d^3 * n^(-α))^k` with `k = v - 2c` and
  `α = 1 - (1/2) log₂ (1 / p_lo) > 0`, summing to `O(2^(4d - d^4/4)) → 0`.
-/

section ElementaryBounds

/-- For `x ≥ 0` and `c ≥ 1`, `(x / c)^c ≤ exp x`. -/
lemma div_pow_le_exp {x : ℝ} (hx : 0 ≤ x) {c : ℕ} (hc : 1 ≤ c) :
    (x / (c : ℝ)) ^ c ≤ Real.exp x := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : x / (c : ℝ) ≤ Real.exp (x / (c : ℝ)) := by
    have := Real.add_one_le_exp (x / (c : ℝ))
    linarith
  calc (x / (c : ℝ)) ^ c
      ≤ (Real.exp (x / (c : ℝ))) ^ c :=
        pow_le_pow_left₀ (div_nonneg hx hc_pos.le) h1 c
    _ = Real.exp ((c : ℝ) * (x / (c : ℝ))) := (Real.exp_nat_mul _ c).symm
    _ = Real.exp x := by congr 1; field_simp [hc_pos.ne']

/-- Binomial Stirling-free bound: `C(n, c) ≤ (e * n / c)^c` for `1 ≤ c`. -/
lemma choose_le_div_pow_exp (n c : ℕ) (hc : 1 ≤ c) :
    (n.choose c : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (c : ℝ)) ^ c := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (c.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos c)
  have h1 : (n.choose c : ℝ) * (c.factorial : ℝ) ≤ (n : ℝ) ^ c := by
    have hnat : n.choose c * c.factorial ≤ n ^ c := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n c
    exact_mod_cast hnat
  have h2 : (c : ℝ) ^ c / (c.factorial : ℝ) ≤ Real.exp (c : ℝ) :=
    Real.pow_div_factorial_le_exp (c : ℝ) (Nat.cast_nonneg c) c
  have h3 : (Real.exp 1) ^ c = Real.exp (c : ℝ) := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [div_pow, mul_pow, h3]
  have h4 : (c : ℝ) ^ c ≤ Real.exp (c : ℝ) * (c.factorial : ℝ) :=
    (div_le_iff₀ hfac_pos).mp h2
  have h5 : (n.choose c : ℝ) * (c : ℝ) ^ c ≤ (Real.exp (c : ℝ) * (n : ℝ) ^ c) := by
    calc (n.choose c : ℝ) * (c : ℝ) ^ c
        ≤ (n.choose c : ℝ) * (Real.exp (c : ℝ) * (c.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
      _ = Real.exp (c : ℝ) * ((n.choose c : ℝ) * (c.factorial : ℝ)) := by ring
      _ ≤ Real.exp (c : ℝ) * (n : ℝ) ^ c :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
  exact (le_div_iff₀ (pow_pos hc_pos c)).mpr h5

/-- Lower bound on falling factorial: `(n / e)^v ≤ n! / (n - v)!` for all `0 ≤ v ≤ n` (`1 ≤ n`). -/
lemma descFactorial_ge_div_exp_pow (n v : ℕ) (hn : 1 ≤ n) (hvn : v ≤ n) :
    ((n : ℝ) / Real.exp 1) ^ v ≤ (n.factorial : ℝ) / ((n - v).factorial : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  let a : ℕ → ℝ := fun k =>
    ((n.factorial : ℝ) / ((n - k).factorial : ℝ)) / (((n : ℝ) / Real.exp 1) ^ k)
  suffices ha : 1 ≤ a v by
    have hpow_pos : 0 < ((n : ℝ) / Real.exp 1) ^ v := pow_pos (div_pos hn_pos he_pos) v
    exact (one_le_div hpow_pos).mp ha
  have ha_step : ∀ k < n, a (k + 1) = a k * (Real.exp 1 * ((n - k : ℕ) : ℝ) / (n : ℝ)) := by
    intro k hkn
    simp only [a]
    have hfac_step : ((n - k).factorial : ℝ) = ((n - k : ℕ) : ℝ) * ((n - (k + 1)).factorial : ℝ) := by
      have hsub : n - k = (n - (k + 1)) + 1 := by omega
      rw [hsub, Nat.factorial_succ]
      push_cast; ring
    have hfac1 : ((n - (k + 1)).factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
    have hnk_ne : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow_ne : ((n : ℝ) / Real.exp 1) ^ k ≠ 0 := (pow_pos (div_pos hn_pos he_pos) k).ne'
    rw [hfac_step, pow_succ]
    field_simp [hfac1, hnk_ne, hpow_ne, hn_pos.ne', he_pos.ne']
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k => by
    simp only [a]; positivity
  by_cases hcond : (n : ℝ) ≤ Real.exp 1 * ((n - v : ℕ) : ℝ)
  · -- Sequence a 0 ≤ a 1 ≤ ... ≤ a v
    have hmono : ∀ k ≤ v, 1 ≤ a k := by
      intro k hk
      induction k with
      | zero =>
        simp only [a, Nat.sub_zero, pow_zero, div_one]
        rw [div_self (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne']
      | succ k ih =>
        have hkn : k < n := by omega
        rw [ha_step k hkn]
        have hratio : 1 ≤ Real.exp 1 * ((n - k : ℕ) : ℝ) / (n : ℝ) := by
          rw [one_le_div hn_pos]
          have hle : ((n - v : ℕ) : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          exact hcond.trans (mul_le_mul_of_nonneg_left hle he_pos.le)
        calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
          _ ≤ a k * (Real.exp 1 * ((n - k : ℕ) : ℝ) / (n : ℝ)) :=
            mul_le_mul (ih (by omega)) hratio zero_le_one (ha_nonneg k)
    exact hmono v (le_refl v)
  · -- Sequence a v ≥ a (v + 1) ≥ ... ≥ a n ≥ 1
    push Not at hcond
    have ha_n : 1 ≤ a n := by
      simp only [a, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one]
      have hpow : ((n : ℝ) / Real.exp 1) ^ n = (n : ℝ) ^ n / Real.exp (n : ℝ) := by
        rw [div_pow, ← Real.exp_nat_mul, mul_one]
      rw [hpow, one_le_div (by positivity), div_le_iff₀ (Real.exp_pos _)]
      have hst := Real.pow_div_factorial_le_exp (n : ℝ) (Nat.cast_nonneg n) n
      have hnf_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have h1 := (div_le_iff₀ hnf_pos).mp hst
      linarith
    have hanti : ∀ m, v + m ≤ n → a (v + m) ≤ a v := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hle
        have hlt : v + m < n := by omega
        rw [← Nat.add_assoc, ha_step (v + m) hlt]
        have hratio : Real.exp 1 * ((n - (v + m) : ℕ) : ℝ) / (n : ℝ) ≤ 1 := by
          rw [div_le_one hn_pos]
          have hle_sub : ((n - (v + m) : ℕ) : ℝ) ≤ ((n - v : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          exact (mul_le_mul_of_nonneg_left hle_sub he_pos.le).trans hcond.le
        calc a (v + m) * (Real.exp 1 * ((n - (v + m) : ℕ) : ℝ) / (n : ℝ))
            ≤ a (v + m) * 1 := mul_le_mul_of_nonneg_left hratio (ha_nonneg _)
          _ = a (v + m) := mul_one _
          _ ≤ a v := ih (by omega)
    have h1 := hanti (n - v) (by omega)
    rw [Nat.add_sub_cancel' hvn] at h1
    exact ha_n.trans h1

/-- Falling-factorial ratio upper bound for small `v < n`:
`n^v * (n - v)! / n! ≤ exp (v^2 / (n - v))`. -/
lemma ratio_factorial_le_exp_pow (n v : ℕ) (hvn : v < n) :
    (n : ℝ) ^ v * ((n - v).factorial : ℝ) / (n.factorial : ℝ) ≤
    Real.exp ((v : ℝ) ^ 2 / ((n - v : ℕ) : ℝ)) := by
  have hprod : (n : ℝ) ^ v * ((n - v).factorial : ℝ) / (n.factorial : ℝ) =
      ∏ j ∈ Finset.range v, (n : ℝ) / ((n - j : ℕ) : ℝ) := by
    induction v with
    | zero =>
      simp [Nat.factorial_ne_zero]
    | succ v ih =>
      rw [Finset.prod_range_succ, ← ih (by omega), pow_succ]
      have hfac : ((n - v).factorial : ℝ) = ((n - v : ℕ) : ℝ) * ((n - (v + 1)).factorial : ℝ) := by
        have hsub : n - v = (n - (v + 1)) + 1 := by omega
        rw [hsub, Nat.factorial_succ]; push_cast; ring
      have hnv_ne : ((n - v : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hnf_ne : (n.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne'
      rw [hfac]; field_simp [hnv_ne, hnf_ne]
  rw [hprod]
  have hnv_pos : (0 : ℝ) < ((n - v : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  calc ∏ j ∈ Finset.range v, (n : ℝ) / ((n - j : ℕ) : ℝ)
      ≤ ∏ _j ∈ Finset.range v, Real.exp ((v : ℝ) / ((n - v : ℕ) : ℝ)) := by
        refine Finset.prod_le_prod (fun j _ => by positivity) fun j hj => ?_
        rw [Finset.mem_range] at hj
        have hnj_pos : (0 : ℝ) < ((n - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hnj_eq : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
        have h1 : (n : ℝ) / ((n - j : ℕ) : ℝ) = 1 + (j : ℝ) / ((n - j : ℕ) : ℝ) := by
          rw [eq_comm, add_comm, div_add_one hnj_pos.ne', hnj_eq]; ring
        have h2 : (j : ℝ) / ((n - j : ℕ) : ℝ) ≤ (v : ℝ) / ((n - v : ℕ) : ℝ) := by
          have hjv : (j : ℝ) ≤ (v : ℝ) := Nat.cast_le.mpr (by omega)
          have hsub : ((n - v : ℕ) : ℝ) ≤ ((n - j : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          calc (j : ℝ) / ((n - j : ℕ) : ℝ)
              ≤ (v : ℝ) / ((n - j : ℕ) : ℝ) := div_le_div_of_nonneg_right hjv hnj_pos.le
            _ ≤ (v : ℝ) / ((n - v : ℕ) : ℝ) := div_le_div_of_nonneg_left (Nat.cast_nonneg v) hnv_pos hsub
        rw [h1]
        have h3 := Real.add_one_le_exp ((v : ℝ) / ((n - v : ℕ) : ℝ))
        linarith
    _ = (Real.exp ((v : ℝ) / ((n - v : ℕ) : ℝ))) ^ v := by
        rw [Finset.prod_const, Finset.card_range]
    _ = Real.exp ((v : ℝ) ^ 2 / ((n - v : ℕ) : ℝ)) := by
        rw [← Real.exp_nat_mul]; congr 1; ring

/-- Binomial expansion on powersets: `(1 + x)^|S| = ∑ T ∈ S.powerset, x^|T|`. -/
lemma one_add_pow_eq_sum_powerset {α : Type*} [DecidableEq α] (S : Finset α) (x : ℝ) :
    (1 + x) ^ S.card = ∑ T ∈ S.powerset, x ^ T.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, pow_succ, ih, Finset.powerset_insert,
      Finset.sum_union]
    · have himg : ∑ T ∈ s.powerset.image (insert a), x ^ T.card =
          ∑ T ∈ s.powerset, x ^ T.card * x := by
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun T hT => ?_
          have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
          rw [Finset.card_insert_of_notMem haT, pow_succ]
        · intro T₁ hT₁ T₂ hT₂ heq
          have ha₁ : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
          have ha₂ : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
          have := congrArg (fun X => X.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      rw [himg, ← Finset.sum_mul]
      ring
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨T', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a T'))

/-- Polynomial over exponential decay: `d^k / 2^(c * d) → 0` for any `c > 0`. -/
lemma tendsto_pow_div_two_rpow (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun d : ℕ => (d : ℝ) ^ k / (2 : ℝ) ^ (c * (d : ℝ))) atTop (nhds 0) := by
  have hr : (1 : ℝ) < (2 : ℝ) ^ c := Real.one_lt_rpow (by norm_num) hc
  have h := tendsto_pow_const_div_const_pow_of_one_lt k hr
  refine h.congr fun d => ?_
  congr 1
  rw [← Real.rpow_natCast ((2 : ℝ) ^ c) d, ← Real.rpow_mul (by norm_num)]

/-- Induced edges on a vertex set `U` satisfy `4^|E(Q_d[U])| ≤ |U|^|U|` for `|U| ≥ 1`. -/
lemma four_pow_inducedEdgeCount_le (d : ℕ) (U : Finset (QVert d)) (hU : 1 ≤ U.card) :
    (4 : ℝ) ^ inducedEdgeCount U ≤ (U.card : ℝ) ^ U.card := by
  have hiso := hypercube_edge_isoperimetric d U
  have hU_pos : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr (by omega)
  have h4 : (4 : ℝ) ^ inducedEdgeCount U = (2 : ℝ) ^ (2 * (inducedEdgeCount U : ℝ)) := by
    have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [← Real.rpow_natCast (4 : ℝ), this, ← Real.rpow_mul (by norm_num)]
  have hU_rpow : (U.card : ℝ) ^ U.card = (2 : ℝ) ^ ((U.card : ℝ) * Real.logb 2 (U.card : ℝ)) := by
    rw [← Real.rpow_natCast (U.card : ℝ), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) hU_pos]
  rw [h4, hU_rpow]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hiso

end ElementaryBounds

section SmallRegime

/-- **Small-Regime Bound (`v(σ) < d^4`)**:
For `1 ≤ d`, `B = d^4 < n = 2^d`, `0 ≤ q`, `1 + q ≤ 4`, and `2 * d^7 ≤ 2^(d / 4)`:
`(1 / n!) * ∑_{σ : v(σ) < B} (1 + q)^|F(σ)| ≤
  exp (B^2 / (n - B)) * exp ((d^2 / 2) * q) * (1 + d^8 * (2 * d^7 / 2^(d / 4))^3)`. -/
theorem small_regime_sum_le (d : ℕ) (hd : 1 ≤ d) {q : ℝ} (hq0 : 0 ≤ q) (hq4 : 1 + q ≤ 4)
    (hBn : d ^ 4 < Fintype.card (QVert d))
    (hdom : 2 * ((d : ℝ) ^ 7) ≤ (2 : ℝ) ^ (d / 4)) :
    let n := Fintype.card (QVert d)
    let B := d ^ 4
    (1 / (n.factorial : ℝ)) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (QVert d) =>
          (activeVerts (overlapEdges d σ)).card < B),
        (1 + q) ^ (overlapEdges d σ).card ≤
    Real.exp ((B : ℝ) ^ 2 / ((n - B : ℕ) : ℝ)) *
      Real.exp (((d : ℝ) ^ 2 / 2) * q) *
      (1 + (d : ℝ) ^ 8 * (2 * (d : ℝ) ^ 7 / (2 : ℝ) ^ (d / 4)) ^ 3) := by
  intro n B
  let m := (hypercube d).edgeFinset.card
  let subSmall := (hypercube d).edgeFinset.powerset.filter fun F => (activeVerts F).card < B
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have h2m : 2 * m = d * n := by
    have := two_mul_hypercube_edgeFinset_card d
    simpa [m, n, card_hypercube_verts] using this
  -- Step 1: Expand (1 + q)^|F(σ)| = ∑_{F ⊆ F(σ)} q^|F| and swap sums
  have hstep1 : (1 / (n.factorial : ℝ)) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (QVert d) =>
          (activeVerts (overlapEdges d σ)).card < B),
        (1 + q) ^ (overlapEdges d σ).card ≤
      ∑ F ∈ subSmall, q ^ F.card *
        (((Finset.univ.filter fun σ : Equiv.Perm (QVert d) => F ⊆ overlapEdges d σ).card : ℝ) /
          (n.factorial : ℝ)) := by
    have hexp : ∀ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (QVert d) =>
        (activeVerts (overlapEdges d σ)).card < B),
        (1 + q) ^ (overlapEdges d σ).card =
        ∑ F ∈ subSmall, if F ⊆ overlapEdges d σ then q ^ F.card else 0 := by
      intro σ hσ
      have hvσ : (activeVerts (overlapEdges d σ)).card < B := (Finset.mem_filter.mp hσ).2
      rw [one_add_pow_eq_sum_powerset, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext F
      simp only [subSmall, Finset.mem_powerset, Finset.mem_filter]
      constructor
      · intro hF
        have hF_sub_Q : F ⊆ (hypercube d).edgeFinset := hF.trans (Finset.filter_subset _ _)
        have hact_sub : activeVerts F ⊆ activeVerts (overlapEdges d σ) := by
          intro v hv
          rw [activeVerts, Finset.mem_filter] at hv ⊢
          rcases hv.2 with ⟨e, he, hve⟩
          exact ⟨Finset.mem_univ v, e, hF he, hve⟩
        exact ⟨⟨hF_sub_Q, (Finset.card_le_card hact_sub).trans_lt hvσ⟩, hF⟩
      · exact fun h => h.2
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun F _ => ?_
    have hsub_le : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (QVert d) =>
          (activeVerts (overlapEdges d σ)).card < B),
        (if F ⊆ overlapEdges d σ then q ^ F.card else 0) ≤
        ∑ σ : Equiv.Perm (QVert d), if F ⊆ overlapEdges d σ then q ^ F.card else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => by split_ifs <;> positivity
    calc (1 / (n.factorial : ℝ)) *
          ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (QVert d) =>
            (activeVerts (overlapEdges d σ)).card < B),
            (if F ⊆ overlapEdges d σ then q ^ F.card else 0)
        ≤ (1 / (n.factorial : ℝ)) *
          ∑ σ : Equiv.Perm (QVert d), (if F ⊆ overlapEdges d σ then q ^ F.card else 0) :=
          mul_le_mul_of_nonneg_left hsub_le (by positivity)
      _ = q ^ F.card *
          (((Finset.univ.filter fun σ : Equiv.Perm (QVert d) => F ⊆ overlapEdges d σ).card : ℝ) /
            (n.factorial : ℝ)) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  -- Step 2: Apply card_perms_containing_subgraph_le and ratio_factorial_le_exp_pow
  let E_fac : ℝ := Real.exp ((B : ℝ) ^ 2 / ((n - B : ℕ) : ℝ))
  have hstep2 : ∑ F ∈ subSmall, q ^ F.card *
        (((Finset.univ.filter fun σ : Equiv.Perm (QVert d) => F ⊆ overlapEdges d σ).card : ℝ) /
          (n.factorial : ℝ)) ≤
      E_fac * ∑ F ∈ subSmall,
        q ^ F.card * ((d : ℝ) ^ ((activeVerts F).card - (activeComps F).card) /
          (n : ℝ) ^ ((activeVerts F).card - (activeComps F).card)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun F hF => ?_
    have hFsub : F ⊆ (hypercube d).edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
    have hFvB : (activeVerts F).card < B := (Finset.mem_filter.mp hF).2
    have hcv : (activeComps F).card ≤ (activeVerts F).card := by
      calc (activeComps F).card = ((activeVerts F).image (compOf F)).card := rfl
        _ ≤ (activeVerts F).card := Finset.card_image_le
    have hperm : ((Finset.univ.filter fun σ : Equiv.Perm (QVert d) => F ⊆ overlapEdges d σ).card : ℝ) ≤
        (n : ℝ) ^ (activeComps F).card * (d : ℝ) ^ ((activeVerts F).card - (activeComps F).card) *
          ((n - (activeVerts F).card).factorial : ℝ) := by
      exact_mod_cast card_perms_containing_subgraph_le d hd hFsub
    have hfac_ratio : (n : ℝ) ^ (activeVerts F).card * ((n - (activeVerts F).card).factorial : ℝ) /
        (n.factorial : ℝ) ≤ E_fac := by
      have h1 := ratio_factorial_le_exp_pow n (activeVerts F).card (hFvB.trans hBn)
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have hnum : ((activeVerts F).card : ℝ) ^ 2 ≤ (B : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hFvB.le) 2
      have hden : ((n - B : ℕ) : ℝ) ≤ ((n - (activeVerts F).card : ℕ) : ℝ) :=
        Nat.cast_le.mpr (by omega)
      have hden_pos : (0 : ℝ) < ((n - B : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      calc ((activeVerts F).card : ℝ) ^ 2 / ((n - (activeVerts F).card : ℕ) : ℝ)
          ≤ (B : ℝ) ^ 2 / ((n - (activeVerts F).card : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hnum (hden_pos.trans_le hden).le
        _ ≤ (B : ℝ) ^ 2 / ((n - B : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden
    have hpow_split : (n : ℝ) ^ (activeVerts F).card =
        (n : ℝ) ^ (activeComps F).card * (n : ℝ) ^ ((activeVerts F).card - (activeComps F).card) := by
      rw [← pow_add, Nat.add_sub_of_le hcv]
    have hbound : (((Finset.univ.filter fun σ : Equiv.Perm (QVert d) => F ⊆ overlapEdges d σ).card : ℝ) /
          (n.factorial : ℝ)) ≤
        E_fac * ((d : ℝ) ^ ((activeVerts F).card - (activeComps F).card) /
          (n : ℝ) ^ ((activeVerts F).card - (activeComps F).card)) := by
      have h1 : (((Finset.univ.filter fun σ : Equiv.Perm (QVert d) => F ⊆ overlapEdges d σ).card : ℝ) /
          (n.factorial : ℝ)) ≤
          ((n : ℝ) ^ (activeVerts F).card * ((n - (activeVerts F).card).factorial : ℝ) / (n.factorial : ℝ)) *
          ((d : ℝ) ^ ((activeVerts F).card - (activeComps F).card) /
            (n : ℝ) ^ ((activeVerts F).card - (activeComps F).card)) := by
        rw [hpow_split]
        have hn_ne : (n : ℝ) ^ ((activeVerts F).card - (activeComps F).card) ≠ 0 :=
          (pow_pos hn_pos _).ne'
        calc (((Finset.univ.filter fun σ : Equiv.Perm (QVert d) => F ⊆ overlapEdges d σ).card : ℝ) /
              (n.factorial : ℝ))
            ≤ ((n : ℝ) ^ (activeComps F).card * (d : ℝ) ^ ((activeVerts F).card - (activeComps F).card) *
                ((n - (activeVerts F).card).factorial : ℝ)) / (n.factorial : ℝ) :=
              div_le_div_of_nonneg_right hperm hnfac_pos.le
          _ = _ := by field_simp [hn_ne, hnfac_pos.ne']
      exact h1.trans (mul_le_mul_of_nonneg_right hfac_ratio (by positivity))
    calc q ^ F.card * _ ≤ q ^ F.card * (E_fac * _) :=
          mul_le_mul_of_nonneg_left hbound (pow_nonneg hq0 _)
      _ = E_fac * (q ^ F.card * _) := by ring
  -- Step 3: Factor each F ∈ subSmall into (matchingPart F, nonMatchingPart F)
  let nonMatchSet := (hypercube d).edgeFinset.powerset.filter fun R =>
    (activeVerts R).card < B ∧ 3 * (activeComps R).card ≤ (activeVerts R).card
  have hfactor : ∑ F ∈ subSmall,
        q ^ F.card * ((d : ℝ) ^ ((activeVerts F).card - (activeComps F).card) /
          (n : ℝ) ^ ((activeVerts F).card - (activeComps F).card)) ≤
      (∑ M ∈ (hypercube d).edgeFinset.powerset, (q * (d : ℝ) / (n : ℝ)) ^ M.card) *
      (∑ R ∈ nonMatchSet,
        q ^ R.card * ((d : ℝ) ^ ((activeVerts R).card - (activeComps R).card) /
          (n : ℝ) ^ ((activeVerts R).card - (activeComps R).card))) := by
    rw [Finset.sum_mul_sum]
    have hmap_sub : subSmall.image (fun F => (matchingPart F, nonMatchingPart F)) ⊆
        (hypercube d).edgeFinset.powerset ×ˢ nonMatchSet := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨F, hF, rfl⟩
      have hFsub : F ⊆ (hypercube d).edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
      have hFvB : (activeVerts F).card < B := (Finset.mem_filter.mp hF).2
      rw [Finset.mem_product, Finset.mem_powerset, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨(Finset.filter_subset _ _).trans hFsub, (Finset.filter_subset _ _).trans hFsub, ?_,
        three_mul_comps_le_verts_nonMatching hFsub⟩
      have hle : (activeVerts (nonMatchingPart F)).card ≤ (activeVerts F).card := by
        rw [← activeVerts_matching_union_nonMatching hFsub]
        exact Finset.card_le_card Finset.subset_union_right
      exact hle.trans_lt hFvB
    have hinj : Set.InjOn (fun F => (matchingPart F, nonMatchingPart F))
        (subSmall : Set (Finset (Sym2 (QVert d)))) := by
      intro F₁ hF₁ F₂ hF₂ heq
      dsimp only at heq
      rcases Prod.mk.inj heq with ⟨hM, hNM⟩
      have h1 : F₁ ⊆ (hypercube d).edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hF₁).1
      have h2 : F₂ ⊆ (hypercube d).edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hF₂).1
      rw [← matchingPart_union_nonMatchingPart h1, ← matchingPart_union_nonMatchingPart h2, hM, hNM]
    have hterm_eq : ∀ F ∈ subSmall,
        q ^ F.card * ((d : ℝ) ^ ((activeVerts F).card - (activeComps F).card) /
          (n : ℝ) ^ ((activeVerts F).card - (activeComps F).card)) =
        (q * (d : ℝ) / (n : ℝ)) ^ (matchingPart F).card *
        (q ^ (nonMatchingPart F).card *
          ((d : ℝ) ^ ((activeVerts (nonMatchingPart F)).card - (activeComps (nonMatchingPart F)).card) /
           (n : ℝ) ^ ((activeVerts (nonMatchingPart F)).card - (activeComps (nonMatchingPart F)).card))) := by
      intro F hF
      have hFsub : F ⊆ (hypercube d).edgeFinset := Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
      have hcardF : F.card = (matchingPart F).card + (nonMatchingPart F).card :=
        (card_matchingPart_add_nonMatchingPart hFsub).symm
      have hv_split : (activeVerts F).card =
          2 * (matchingPart F).card + (activeVerts (nonMatchingPart F)).card := by
        rw [← activeVerts_matching_union_nonMatching hFsub,
          Finset.card_union_of_disjoint (activeVerts_matching_disjoint_nonMatching hFsub),
          (matchingPart_card_eq_comps hFsub).2]
      have hc_split : (activeComps F).card =
          (matchingPart F).card + (activeComps (nonMatchingPart F)).card :=
        activeComps_card_split hFsub
      have hnm_cv : (activeComps (nonMatchingPart F)).card ≤ (activeVerts (nonMatchingPart F)).card := by
        have := three_mul_comps_le_verts_nonMatching hFsub; omega
      have hdiff : (activeVerts F).card - (activeComps F).card =
          (matchingPart F).card +
            ((activeVerts (nonMatchingPart F)).card - (activeComps (nonMatchingPart F)).card) := by
        omega
      rw [hcardF, hdiff, pow_add, pow_add, pow_add, div_pow, mul_pow]
      ring
    calc ∑ F ∈ subSmall,
          q ^ F.card * ((d : ℝ) ^ ((activeVerts F).card - (activeComps F).card) /
            (n : ℝ) ^ ((activeVerts F).card - (activeComps F).card))
        = ∑ F ∈ subSmall,
          (q * (d : ℝ) / (n : ℝ)) ^ (matchingPart F).card *
          (q ^ (nonMatchingPart F).card *
            ((d : ℝ) ^ ((activeVerts (nonMatchingPart F)).card - (activeComps (nonMatchingPart F)).card) /
             (n : ℝ) ^ ((activeVerts (nonMatchingPart F)).card - (activeComps (nonMatchingPart F)).card))) :=
          Finset.sum_congr rfl hterm_eq
      _ = ∑ p ∈ subSmall.image (fun F => (matchingPart F, nonMatchingPart F)),
          (q * (d : ℝ) / (n : ℝ)) ^ p.1.card *
          (q ^ p.2.card *
            ((d : ℝ) ^ ((activeVerts p.2).card - (activeComps p.2).card) /
             (n : ℝ) ^ ((activeVerts p.2).card - (activeComps p.2).card))) :=
          (Finset.sum_image (f := fun p : Finset (Sym2 (QVert d)) × Finset (Sym2 (QVert d)) =>
            (q * (d : ℝ) / (n : ℝ)) ^ p.1.card *
            (q ^ p.2.card *
              ((d : ℝ) ^ ((activeVerts p.2).card - (activeComps p.2).card) /
               (n : ℝ) ^ ((activeVerts p.2).card - (activeComps p.2).card)))) hinj).symm
      _ ≤ ∑ p ∈ (hypercube d).edgeFinset.powerset ×ˢ nonMatchSet,
          (q * (d : ℝ) / (n : ℝ)) ^ p.1.card *
          (q ^ p.2.card *
            ((d : ℝ) ^ ((activeVerts p.2).card - (activeComps p.2).card) /
             (n : ℝ) ^ ((activeVerts p.2).card - (activeComps p.2).card))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hmap_sub fun _ _ _ => by positivity
      _ = _ := Finset.sum_product _ _ _
  -- Step 4: Bound matching factor ≤ exp ((d^2 / 2) * q)
  have hmatch_le : ∑ M ∈ (hypercube d).edgeFinset.powerset, (q * (d : ℝ) / (n : ℝ)) ^ M.card ≤
      Real.exp (((d : ℝ) ^ 2 / 2) * q) := by
    rw [← one_add_pow_eq_sum_powerset]
    have h1 : 1 + q * (d : ℝ) / (n : ℝ) ≤ Real.exp (q * (d : ℝ) / (n : ℝ)) := by
      have := Real.add_one_le_exp (q * (d : ℝ) / (n : ℝ)); linarith
    calc (1 + q * (d : ℝ) / (n : ℝ)) ^ m
        ≤ (Real.exp (q * (d : ℝ) / (n : ℝ))) ^ m :=
          pow_le_pow_left₀ (by positivity) h1 m
      _ = Real.exp ((m : ℝ) * (q * (d : ℝ) / (n : ℝ))) := (Real.exp_nat_mul _ m).symm
      _ = Real.exp (((d : ℝ) ^ 2 / 2) * q) := by
          congr 1
          have h2m_r : (2 : ℝ) * (m : ℝ) = (d : ℝ) * (n : ℝ) := by exact_mod_cast h2m
          field_simp [hn_pos.ne']
          nlinarith [h2m_r]
  -- Step 5: Bound non-matching factor ≤ 1 + d^8 * (2 d^7 / 2^(d/4))^3
  have hnonmatch_le : ∑ R ∈ nonMatchSet,
        q ^ R.card * ((d : ℝ) ^ ((activeVerts R).card - (activeComps R).card) /
          (n : ℝ) ^ ((activeVerts R).card - (activeComps R).card)) ≤
      1 + (d : ℝ) ^ 8 * (2 * (d : ℝ) ^ 7 / (2 : ℝ) ^ (d / 4)) ^ 3 := by
    -- Split off R = ∅ (contributes 1) from R ≠ ∅ (which has 3 ≤ v_R < B, 1 ≤ c_R, 3 c_R ≤ v_R)
    have hempty_mem : (∅ : Finset (Sym2 (QVert d))) ∈ nonMatchSet := by
      have hBpos : 0 < B := pow_pos (by omega) 4
      simp [nonMatchSet, activeVerts, activeComps, hBpos]
    rw [← Finset.add_sum_erase _ _ hempty_mem]
    have hempty_val : q ^ (∅ : Finset (Sym2 (QVert d))).card *
        ((d : ℝ) ^ ((activeVerts (∅ : Finset (Sym2 (QVert d)))).card -
            (activeComps (∅ : Finset (Sym2 (QVert d)))).card) /
          (n : ℝ) ^ ((activeVerts (∅ : Finset (Sym2 (QVert d)))).card -
            (activeComps (∅ : Finset (Sym2 (QVert d)))).card)) = 1 := by
      simp [activeVerts, activeComps]
    rw [hempty_val]
    refine add_le_add (le_refl 1) ?_
    -- Group R ∈ nonMatchSet.erase ∅ by (v_R, c_R) ∈ Finset.Ico 3 B ×ˢ Finset.range B
    let pairs := Finset.Ico 3 B ×ˢ Finset.range B
    have hmap_vc : ∀ R ∈ nonMatchSet.erase ∅,
        ((activeVerts R).card, (activeComps R).card) ∈ pairs := by
      intro R hR
      rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset] at hR
      have hRne : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hR.1
      have hAne : (activeVerts R).Nonempty := by
        rcases hRne with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b => exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, s(a, b), he, Sym2.mem_mk_left a b⟩⟩
      have hCpos : 1 ≤ (activeComps R).card := Finset.card_pos.mpr (hAne.image _)
      have h3 : 3 * (activeComps R).card ≤ (activeVerts R).card := hR.2.2.2
      rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_range]
      omega
    have hgroup : ∑ R ∈ nonMatchSet.erase ∅,
          q ^ R.card * ((d : ℝ) ^ ((activeVerts R).card - (activeComps R).card) /
            (n : ℝ) ^ ((activeVerts R).card - (activeComps R).card)) =
        ∑ vc ∈ pairs, ∑ R ∈ (nonMatchSet.erase ∅).filter (fun R =>
            (activeVerts R).card = vc.1 ∧ (activeComps R).card = vc.2),
          q ^ R.card * ((d : ℝ) ^ (vc.1 - vc.2) / (n : ℝ) ^ (vc.1 - vc.2)) := by
      rw [← Finset.sum_fiberwise_of_maps_to hmap_vc]
      refine Finset.sum_congr rfl fun vc _ => ?_
      refine Finset.sum_congr (by ext R; simp [Prod.ext_iff]) fun R hR => ?_
      have hvc := (Finset.mem_filter.mp hR).2
      rw [hvc.1, hvc.2]
    rw [hgroup]
    -- Bound each (v_R, c_R) fiber by (2 * d^7 / 2^(d/4))^3
    have hpair_le : ∀ vc ∈ pairs,
        ∑ R ∈ (nonMatchSet.erase ∅).filter (fun R =>
            (activeVerts R).card = vc.1 ∧ (activeComps R).card = vc.2),
          q ^ R.card * ((d : ℝ) ^ (vc.1 - vc.2) / (n : ℝ) ^ (vc.1 - vc.2)) ≤
        (2 * (d : ℝ) ^ 7 / (2 : ℝ) ^ (d / 4)) ^ 3 := by
      intro ⟨vR, cR⟩ hvc
      rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hvc
      let fib := (nonMatchSet.erase ∅).filter (fun R => (activeVerts R).card = vR ∧ (activeComps R).card = cR)
      by_cases hfib_ne : fib.Nonempty
      · obtain ⟨R₀, hR₀⟩ := hfib_ne
        have h3c : 3 * cR ≤ vR := by
          have h1 := (Finset.mem_filter.mp hR₀).1
          have h2 := (Finset.mem_filter.mp (Finset.mem_erase.mp h1).2).2.2
          have h3 := (Finset.mem_filter.mp hR₀).2
          omega
        -- Group fib by U = activeVerts R
        let Uset := fib.image activeVerts
        have hUcard : (Uset.card : ℝ) ≤ (n : ℝ) ^ cR * (2 : ℝ) ^ vR * (d : ℝ) ^ (2 * (vR - cR)) := by
          have hsub_U : Uset ⊆ (Finset.univ.filter fun R : Finset (Sym2 (QVert d)) =>
              R ⊆ (hypercube d).edgeFinset ∧ (activeVerts R).card = vR ∧
                (activeComps R).card = cR).image activeVerts := by
            refine Finset.image_subset_image fun R hR => ?_
            rw [Finset.mem_filter] at hR ⊢
            exact ⟨Finset.mem_univ _, Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hR.1).2).1,
              hR.2.1, hR.2.2⟩
          have hle1 : Uset.card ≤ (n.choose cR) * (2 ^ vR) * (d ^ (2 * (vR - cR))) :=
            (Finset.card_le_card hsub_U).trans (card_activeVerts_with_vc_le d vR cR)
          have hch : (n.choose cR : ℝ) ≤ (n : ℝ) ^ cR := by
            have : n.choose cR ≤ n ^ cR := by
              calc n.choose cR ≤ n.choose cR * cR.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos cR)
                _ = n.descFactorial cR := by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
                _ ≤ n ^ cR := Nat.descFactorial_le_pow n cR
            exact_mod_cast this
          have hle1_r : (Uset.card : ℝ) ≤ (n.choose cR : ℝ) * (2 : ℝ) ^ vR * (d : ℝ) ^ (2 * (vR - cR)) := by
            exact_mod_cast hle1
          exact hle1_r.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hch (by positivity)) (by positivity))
        -- For each U ∈ Uset, ∑_{R ∈ fib : activeVerts R = U} q^|R| ≤ (d^4)^vR
        have hU_sum : ∀ U ∈ Uset,
            ∑ R ∈ fib.filter (fun R => activeVerts R = U), q ^ R.card ≤ ((d : ℝ) ^ 4) ^ vR := by
          intro U hU
          rcases Finset.mem_image.mp hU with ⟨R₁, hR₁, rfl⟩
          have hUcard_eq : (activeVerts R₁).card = vR := (Finset.mem_filter.mp hR₁).2.1
          let indE := (hypercube d).edgeFinset.filter fun e => ∀ v ∈ e, v ∈ activeVerts R₁
          have hsub_ind : fib.filter (fun R => activeVerts R = activeVerts R₁) ⊆ indE.powerset := by
            intro R hR
            rw [Finset.mem_powerset]
            intro e he
            rw [Finset.mem_filter] at hR
            have hRsub : R ⊆ (hypercube d).edgeFinset :=
              Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hR.1).1).2).1
            rw [Finset.mem_filter]
            refine ⟨hRsub he, fun v hv => ?_⟩
            rw [← hR.2, activeVerts, Finset.mem_filter]
            exact ⟨Finset.mem_univ v, e, he, hv⟩
          calc ∑ R ∈ fib.filter (fun R => activeVerts R = activeVerts R₁), q ^ R.card
              ≤ ∑ R ∈ indE.powerset, q ^ R.card :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_ind fun _ _ _ => pow_nonneg hq0 _
            _ = (1 + q) ^ indE.card := (one_add_pow_eq_sum_powerset indE q).symm
            _ ≤ (4 : ℝ) ^ indE.card := pow_le_pow_left₀ (by linarith) hq4 _
            _ ≤ ((activeVerts R₁).card : ℝ) ^ (activeVerts R₁).card :=
                four_pow_inducedEdgeCount_le d (activeVerts R₁) (by omega)
            _ = (vR : ℝ) ^ vR := by rw [hUcard_eq]
            _ ≤ ((d : ℝ) ^ 4) ^ vR := by
                refine pow_le_pow_left₀ (Nat.cast_nonneg vR) ?_ vR
                have hlt : (vR : ℝ) ≤ (B : ℝ) := Nat.cast_le.mpr hvc.1.2.le
                simpa [B] using hlt
        have hfib_sum : ∑ R ∈ fib, q ^ R.card ≤ (Uset.card : ℝ) * ((d : ℝ) ^ 4) ^ vR := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := activeVerts) (fun R hR => Finset.mem_image_of_mem _ hR)]
          calc ∑ U ∈ Uset, ∑ R ∈ fib.filter (fun R => activeVerts R = U), q ^ R.card
              ≤ ∑ _U ∈ Uset, ((d : ℝ) ^ 4) ^ vR := Finset.sum_le_sum hU_sum
            _ = (Uset.card : ℝ) * ((d : ℝ) ^ 4) ^ vR := by rw [Finset.sum_const, nsmul_eq_mul]
        -- Combine Uset.card, ((d^4)^vR), and (d / n)^(vR - cR)
        have hpow_n : (2 : ℝ) ^ ((d / 4) * vR) ≤ (n : ℝ) ^ (vR - 2 * cR) := by
          have hn2 : n = 2 ^ d := card_hypercube_verts d
          have hexp_le : (d / 4) * vR ≤ d * (vR - 2 * cR) := by
            have h1 : 4 * (d / 4) ≤ d := Nat.mul_div_le d 4
            have h2 : vR ≤ 3 * (vR - 2 * cR) := by omega
            have h3 : 4 * ((d / 4) * vR) ≤ d * vR := by
              calc 4 * ((d / 4) * vR) = (4 * (d / 4)) * vR := by ring
                _ ≤ d * vR := Nat.mul_le_mul_right vR h1
            have h4 : d * vR ≤ 4 * (d * (vR - 2 * cR)) := by
              calc d * vR ≤ d * (3 * (vR - 2 * cR)) := Nat.mul_le_mul_left d h2
                _ = 3 * (d * (vR - 2 * cR)) := by ring
                _ ≤ 4 * (d * (vR - 2 * cR)) := by omega
            omega
          rw [hn2, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
          exact pow_le_pow_right₀ (by norm_num) hexp_le
        have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
        have hd_pow : (d : ℝ) ^ (2 * (vR - cR)) * (d : ℝ) ^ (vR - cR) ≤ (d : ℝ) ^ (3 * vR) := by
          rw [← pow_add]
          exact pow_le_pow_right₀ hd_ge1 (by omega)
        have hratio_le : (2 * (d : ℝ) ^ 7 / (2 : ℝ) ^ (d / 4)) ≤ 1 := by
          exact (div_le_one (by positivity)).mpr hdom
        calc ∑ R ∈ fib, q ^ R.card * ((d : ℝ) ^ (vR - cR) / (n : ℝ) ^ (vR - cR))
            = (∑ R ∈ fib, q ^ R.card) * ((d : ℝ) ^ (vR - cR) / (n : ℝ) ^ (vR - cR)) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ ((Uset.card : ℝ) * ((d : ℝ) ^ 4) ^ vR) * ((d : ℝ) ^ (vR - cR) / (n : ℝ) ^ (vR - cR)) :=
              mul_le_mul_of_nonneg_right hfib_sum (by positivity)
          _ ≤ (((n : ℝ) ^ cR * (2 : ℝ) ^ vR * (d : ℝ) ^ (2 * (vR - cR))) * ((d : ℝ) ^ 4) ^ vR) *
                ((d : ℝ) ^ (vR - cR) / (n : ℝ) ^ (vR - cR)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hUcard (by positivity)) (by positivity)
          _ = ((2 : ℝ) ^ vR * ((d : ℝ) ^ (2 * (vR - cR)) * (d : ℝ) ^ (vR - cR)) * ((d : ℝ) ^ 4) ^ vR) /
                (n : ℝ) ^ (vR - 2 * cR) := by
              have hsplit_n : (n : ℝ) ^ (vR - cR) = (n : ℝ) ^ cR * (n : ℝ) ^ (vR - 2 * cR) := by
                rw [← pow_add, show cR + (vR - 2 * cR) = vR - cR by omega]
              rw [hsplit_n]
              have hnc_ne : (n : ℝ) ^ cR ≠ 0 := (pow_pos hn_pos cR).ne'
              have hnv_ne : (n : ℝ) ^ (vR - 2 * cR) ≠ 0 := (pow_pos hn_pos _).ne'
              field_simp [hnc_ne, hnv_ne]
          _ ≤ ((2 : ℝ) ^ vR * (d : ℝ) ^ (3 * vR) * ((d : ℝ) ^ 4) ^ vR) / (2 : ℝ) ^ ((d / 4) * vR) := by
              have hnum : (2 : ℝ) ^ vR * ((d : ℝ) ^ (2 * (vR - cR)) * (d : ℝ) ^ (vR - cR)) * ((d : ℝ) ^ 4) ^ vR ≤
                  (2 : ℝ) ^ vR * (d : ℝ) ^ (3 * vR) * ((d : ℝ) ^ 4) ^ vR :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd_pow (by positivity)) (by positivity)
              calc _ ≤ ((2 : ℝ) ^ vR * (d : ℝ) ^ (3 * vR) * ((d : ℝ) ^ 4) ^ vR) / (n : ℝ) ^ (vR - 2 * cR) :=
                    div_le_div_of_nonneg_right hnum (by positivity)
                _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_n
          _ = (2 * (d : ℝ) ^ 7 / (2 : ℝ) ^ (d / 4)) ^ vR := by
              rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]
              congr 3; ring
          _ ≤ (2 * (d : ℝ) ^ 7 / (2 : ℝ) ^ (d / 4)) ^ 3 :=
              pow_le_pow_of_le_one (by positivity) hratio_le hvc.1.1
      · change ∑ R ∈ fib, _ ≤ _
        rw [Finset.not_nonempty_iff_eq_empty.mp hfib_ne, Finset.sum_empty]
        positivity
    calc ∑ vc ∈ pairs, ∑ R ∈ (nonMatchSet.erase ∅).filter (fun R =>
            (activeVerts R).card = vc.1 ∧ (activeComps R).card = vc.2),
          q ^ R.card * ((d : ℝ) ^ (vc.1 - vc.2) / (n : ℝ) ^ (vc.1 - vc.2))
        ≤ ∑ _vc ∈ pairs, (2 * (d : ℝ) ^ 7 / (2 : ℝ) ^ (d / 4)) ^ 3 :=
          Finset.sum_le_sum hpair_le
      _ = (pairs.card : ℝ) * (2 * (d : ℝ) ^ 7 / (2 : ℝ) ^ (d / 4)) ^ 3 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) ^ 8 * (2 * (d : ℝ) ^ 7 / (2 : ℝ) ^ (d / 4)) ^ 3 := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have hcard_le : pairs.card ≤ B * B := by
            simp only [pairs, Finset.card_product, Nat.card_Ico, Finset.card_range]
            exact Nat.mul_le_mul_right B (by omega)
          have hcard_r : (pairs.card : ℝ) ≤ (B : ℝ) * (B : ℝ) := by exact_mod_cast hcard_le
          simpa [B, show ((d : ℝ) ^ 4) * ((d : ℝ) ^ 4) = (d : ℝ) ^ 8 by ring] using hcard_r
  -- Combine Steps 1–5
  calc _ ≤ _ := hstep1
    _ ≤ E_fac * _ := hstep2
    _ ≤ E_fac * ((∑ M ∈ (hypercube d).edgeFinset.powerset, (q * (d : ℝ) / (n : ℝ)) ^ M.card) *
          (∑ R ∈ nonMatchSet, q ^ R.card * ((d : ℝ) ^ ((activeVerts R).card - (activeComps R).card) /
            (n : ℝ) ^ ((activeVerts R).card - (activeComps R).card)))) :=
        mul_le_mul_of_nonneg_left hfactor (Real.exp_pos _).le
    _ ≤ E_fac * (Real.exp (((d : ℝ) ^ 2 / 2) * q) *
          (1 + (d : ℝ) ^ 8 * (2 * (d : ℝ) ^ 7 / (2 : ℝ) ^ (d / 4)) ^ 3)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hmatch_le hnonmatch_le (Finset.sum_nonneg fun _ _ => by positivity)
            (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ = _ := by ring

end SmallRegime

section TailRegime

/-- **Single `(v, c)` Term Bound in the Tail Regime (`v ≥ d^4`)**:
For `1 ≤ d`, `1/4 < p_lo ≤ 1`, `α = 1 - (1/2) log₂ (1 / p_lo) > 0`, and any `v, c` with
`1 ≤ c`, `2 * c ≤ v`, `v ≤ n = 2^d`, letting `k = v - 2 * c`:
`(1 / n!) * ∑_{σ : v(σ) = v, c(σ) = c} p_lo^(-|F(σ)|) ≤
  n^2 * ((4 * e^3 * d^3 / p_lo) / c)^c * (2 * e * d^3 * (2 : ℝ)^(-α * d))^k`. -/
lemma tail_vc_term_le (d v c : ℕ) (hd : 1 ≤ d) (hc : 1 ≤ c) (h2cv : 2 * c ≤ v)
    (hvn : v ≤ Fintype.card (QVert d))
    {p_lo : ℝ} (hp_lo : (1 : ℝ) / 4 < p_lo) (hp_le1 : p_lo ≤ 1) :
    let n := Fintype.card (QVert d)
    let α : ℝ := 1 - (1 / 2) * Real.logb 2 (1 / p_lo)
    let k : ℕ := v - 2 * c
    (1 / (n.factorial : ℝ)) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (QVert d) =>
          (activeVerts (overlapEdges d σ)).card = v ∧
          (activeComps (overlapEdges d σ)).card = c),
        (1 / p_lo) ^ (overlapEdges d σ).card ≤
    (n : ℝ) ^ 2 *
      ((4 * Real.exp 3 * (d : ℝ) ^ 3 / p_lo) / (c : ℝ)) ^ c *
      (2 * Real.exp 1 * (d : ℝ) ^ 3 / (2 : ℝ) ^ (α * (d : ℝ))) ^ k := by
  intro n α k
  have hp_pos : 0 < p_lo := by linarith
  have h1p_ge1 : 1 ≤ 1 / p_lo := (one_le_div hp_pos).mpr hp_le1
  have hn_eq : n = 2 ^ d := card_hypercube_verts d
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by rw [hn_eq]; positivity)
  have hnfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  let Svc := Finset.univ.filter (fun σ : Equiv.Perm (QVert d) =>
    (activeVerts (overlapEdges d σ)).card = v ∧ (activeComps (overlapEdges d σ)).card = c)
  -- Step 1: Bound (1 / p_lo)^|F(σ)| for every σ ∈ Svc via card_edges_le_component_iso
  have hpow_bound : ∀ σ ∈ Svc,
      (1 / p_lo) ^ (overlapEdges d σ).card ≤
      (n : ℝ) ^ 2 * (1 / p_lo) ^ c * ((2 : ℝ) ^ ((1 - α) * (d : ℝ))) ^ k := by
    intro σ hσ
    have hFv : (activeVerts (overlapEdges d σ)).card = v := (Finset.mem_filter.mp hσ).2.1
    have hFc : (activeComps (overlapEdges d σ)).card = c := (Finset.mem_filter.mp hσ).2.2
    have hFsub : overlapEdges d σ ⊆ (hypercube d).edgeFinset := Finset.filter_subset _ _
    have hFne : (overlapEdges d σ).Nonempty := by
      have hAne : (activeVerts (overlapEdges d σ)).Nonempty :=
        Finset.card_pos.mp (by omega)
      rcases hAne with ⟨u, hu⟩
      rcases (Finset.mem_filter.mp hu).2 with ⟨e, he, _⟩
      exact ⟨e, he⟩
    have hiso := card_edges_le_component_iso hFsub hFne
    rw [hFv, hFc] at hiso
    have hk2_le_n : k + 2 ≤ n := by omega
    have hlog_le_d : Real.logb 2 ((k + 2 : ℕ) : ℝ) ≤ (d : ℝ) := by
      calc Real.logb 2 ((k + 2 : ℕ) : ℝ)
          ≤ Real.logb 2 (n : ℝ) :=
            Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hk2_le_n)
        _ = (d : ℝ) := by
            rw [hn_eq, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
    have hF_le : ((overlapEdges d σ).card : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * (d : ℝ) / 2 + (c : ℝ) := by
      have h1 : ((k + 2 : ℕ) : ℝ) * Real.logb 2 ((k + 2 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * (d : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_le_d (Nat.cast_nonneg _)
      have hc1 : ((c - 1 : ℕ) : ℝ) ≤ (c : ℝ) := Nat.cast_le.mpr (Nat.sub_le c 1)
      have hk_eq : v - 2 * c + 2 = k + 2 := rfl
      rw [hk_eq] at hiso
      linarith
    -- Convert (1 / p_lo) = 2^(2 * (1 - α))
    have h1p_eq : 1 / p_lo = (2 : ℝ) ^ (2 * (1 - α)) := by
      have h2a : 2 * (1 - α) = Real.logb 2 (1 / p_lo) := by simp only [α]; ring
      rw [h2a, Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
    have h1a_lt1 : 1 - α < 1 := by
      have hlt4 : 1 / p_lo < 4 := by
        rw [div_lt_iff₀ hp_pos]; linarith
      have hlog4 : Real.logb 2 4 = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
          Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
      have hlog_lt2 : Real.logb 2 (1 / p_lo) < 2 :=
        calc Real.logb 2 (1 / p_lo) < Real.logb 2 4 := Real.logb_lt_logb (by norm_num) (by positivity) hlt4
          _ = 2 := hlog4
      simp only [α]; linarith
    calc (1 / p_lo) ^ (overlapEdges d σ).card
        = (1 / p_lo) ^ (((overlapEdges d σ).card : ℝ)) := (Real.rpow_natCast _ _).symm
      _ ≤ (1 / p_lo) ^ (((k + 2 : ℕ) : ℝ) * (d : ℝ) / 2 + (c : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le h1p_ge1 hF_le
      _ = (1 / p_lo) ^ (((k + 2 : ℕ) : ℝ) * (d : ℝ) / 2) * (1 / p_lo) ^ (c : ℝ) :=
          Real.rpow_add (by positivity) _ _
      _ = (2 : ℝ) ^ ((1 - α) * (d : ℝ) * (k + 2 : ℝ)) * (1 / p_lo) ^ c := by
          rw [Real.rpow_natCast, h1p_eq, ← Real.rpow_mul (by norm_num)]
          congr 2; push_cast; ring
      _ = (2 : ℝ) ^ (2 * (1 - α) * (d : ℝ)) * (1 / p_lo) ^ c *
            ((2 : ℝ) ^ ((1 - α) * (d : ℝ))) ^ k := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 - α) * (d : ℝ))) k,
            ← Real.rpow_mul (by norm_num)]
          have hadd : (1 - α) * (d : ℝ) * (k + 2 : ℝ) =
              2 * (1 - α) * (d : ℝ) + (1 - α) * (d : ℝ) * (k : ℝ) := by ring
          rw [hadd, Real.rpow_add (by norm_num)]; ring
      _ ≤ (n : ℝ) ^ 2 * (1 / p_lo) ^ c * ((2 : ℝ) ^ ((1 - α) * (d : ℝ))) ^ k := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
          have hn2_eq : (n : ℝ) ^ 2 = (2 : ℝ) ^ (2 * (d : ℝ)) := by
            rw [hn_eq, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← Real.rpow_natCast]
            congr 1; push_cast; ring
          rw [hn2_eq]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) d])
  -- Step 2: Apply card_perms_with_vc_le, choose_le_div_pow_exp, and descFactorial_ge_div_exp_pow
  have hSvc_card : (Svc.card : ℝ) / (n.factorial : ℝ) ≤
      (Real.exp 1 * (n : ℝ) / (c : ℝ)) ^ c * (2 : ℝ) ^ v * (d : ℝ) ^ (3 * (v - c)) *
      (n : ℝ) ^ c / ((n : ℝ) / Real.exp 1) ^ v := by
    have h1 : (Svc.card : ℝ) ≤ (n.choose c : ℝ) * (2 : ℝ) ^ v * (d : ℝ) ^ (2 * (v - c)) *
        (n : ℝ) ^ c * (d : ℝ) ^ (v - c) * ((n - v).factorial : ℝ) := by
      exact_mod_cast card_perms_with_vc_le d hd v c
    have h2 : (n.choose c : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (c : ℝ)) ^ c :=
      choose_le_div_pow_exp n c hc
    have h3 : ((n - v).factorial : ℝ) / (n.factorial : ℝ) ≤ 1 / ((n : ℝ) / Real.exp 1) ^ v := by
      have hdesc := descFactorial_ge_div_exp_pow n v (by omega) hvn
      have hnvf_pos : (0 : ℝ) < ((n - v).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hpow_pos : 0 < ((n : ℝ) / Real.exp 1) ^ v := pow_pos (div_pos hn_pos (Real.exp_pos 1)) v
      rw [div_le_div_iff₀ hnfac_pos hpow_pos, one_mul]
      linarith [(le_div_iff₀ hnvf_pos).mp hdesc]
    have hd_pow : (d : ℝ) ^ (2 * (v - c)) * (d : ℝ) ^ (v - c) = (d : ℝ) ^ (3 * (v - c)) := by
      rw [← pow_add]; congr 1; omega
    calc (Svc.card : ℝ) / (n.factorial : ℝ)
        ≤ ((n.choose c : ℝ) * (2 : ℝ) ^ v * (d : ℝ) ^ (2 * (v - c)) *
            (n : ℝ) ^ c * (d : ℝ) ^ (v - c)) * (((n - v).factorial : ℝ) / (n.factorial : ℝ)) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h1 hnfac_pos.le
      _ ≤ ((Real.exp 1 * (n : ℝ) / (c : ℝ)) ^ c * (2 : ℝ) ^ v * (d : ℝ) ^ (3 * (v - c)) *
            (n : ℝ) ^ c) * (1 / ((n : ℝ) / Real.exp 1) ^ v) := by
          have hnum : (n.choose c : ℝ) * (2 : ℝ) ^ v * (d : ℝ) ^ (2 * (v - c)) * (n : ℝ) ^ c * (d : ℝ) ^ (v - c) ≤
              (Real.exp 1 * (n : ℝ) / (c : ℝ)) ^ c * (2 : ℝ) ^ v * (d : ℝ) ^ (3 * (v - c)) * (n : ℝ) ^ c := by
            have heq : (n.choose c : ℝ) * (2 : ℝ) ^ v * (d : ℝ) ^ (2 * (v - c)) * (n : ℝ) ^ c * (d : ℝ) ^ (v - c) =
                (n.choose c : ℝ) * (2 : ℝ) ^ v * (d : ℝ) ^ (3 * (v - c)) * (n : ℝ) ^ c := by
              rw [← hd_pow]; ring
            rw [heq]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)) (by positivity)
          exact mul_le_mul hnum h3 (by positivity) (by positivity)
      _ = _ := by ring
  -- Step 3: Multiply Step 1 and Step 2 and cancel powers of n!
  have halg : ((Real.exp 1 * (n : ℝ) / (c : ℝ)) ^ c * (2 : ℝ) ^ v * (d : ℝ) ^ (3 * (v - c)) *
        (n : ℝ) ^ c / ((n : ℝ) / Real.exp 1) ^ v) *
        ((n : ℝ) ^ 2 * (1 / p_lo) ^ c * ((2 : ℝ) ^ ((1 - α) * (d : ℝ))) ^ k) =
      (n : ℝ) ^ 2 *
        ((4 * Real.exp 3 * (d : ℝ) ^ 3 / p_lo) / (c : ℝ)) ^ c *
        (2 * Real.exp 1 * (d : ℝ) ^ 3 / (2 : ℝ) ^ (α * (d : ℝ))) ^ k := by
    have hv_eq : v = 2 * c + k := by omega
    have hvc_eq : v - c = c + k := by omega
    have hn_rpow : (n : ℝ) = (2 : ℝ) ^ (d : ℝ) := by
      rw [hn_eq, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    have h2_cancel : (2 : ℝ) ^ ((1 - α) * (d : ℝ)) / (n : ℝ) = 1 / (2 : ℝ) ^ (α * (d : ℝ)) := by
      rw [hn_rpow, div_eq_div_iff (by positivity) (by positivity), one_mul,
        ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hvc_eq, hv_eq]
    have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2a_ne : (2 : ℝ) ^ (α * (d : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have h2_split : (2 : ℝ) ^ ((1 - α) * (d : ℝ)) = (n : ℝ) / (2 : ℝ) ^ (α * (d : ℝ)) := by
      have := (div_eq_iff hn_pos.ne').mp h2_cancel
      rw [this]; ring
    rw [h2_split, he3]
    simp only [mul_add, pow_add, pow_mul, div_pow, mul_pow]
    field_simp [hn_pos.ne', hc_ne, hp_pos.ne', h2a_ne, (Real.exp_pos 1).ne']
    ring
  calc (1 / (n.factorial : ℝ)) * ∑ σ ∈ Svc, (1 / p_lo) ^ (overlapEdges d σ).card
      ≤ (1 / (n.factorial : ℝ)) * ∑ _σ ∈ Svc,
          ((n : ℝ) ^ 2 * (1 / p_lo) ^ c * ((2 : ℝ) ^ ((1 - α) * (d : ℝ))) ^ k) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpow_bound) (by positivity)
    _ = ((Svc.card : ℝ) / (n.factorial : ℝ)) *
          ((n : ℝ) ^ 2 * (1 / p_lo) ^ c * ((2 : ℝ) ^ ((1 - α) * (d : ℝ))) ^ k) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ((Real.exp 1 * (n : ℝ) / (c : ℝ)) ^ c * (2 : ℝ) ^ v * (d : ℝ) ^ (3 * (v - c)) *
          (n : ℝ) ^ c / ((n : ℝ) / Real.exp 1) ^ v) *
          ((n : ℝ) ^ 2 * (1 / p_lo) ^ c * ((2 : ℝ) ^ ((1 - α) * (d : ℝ))) ^ k) :=
        mul_le_mul_of_nonneg_right hSvc_card (by positivity)
    _ = _ := halg

/-- **Tail Regime Sum tends to 0**:
For any fixed `p_lo ∈ (1/4, 1]`,
`(1 / n!) * ∑_{σ : v(σ) ≥ d^4} (1 / p_lo)^|F(σ)| → 0` as `d → ∞`. -/
theorem tendsto_tail_sum_zero {p_lo : ℝ} (hp_lo : (1 : ℝ) / 4 < p_lo) (hp_le1 : p_lo ≤ 1) :
    Tendsto (fun d : ℕ =>
      (1 / ((Fintype.card (QVert d)).factorial : ℝ)) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (QVert d) =>
            d ^ 4 ≤ (activeVerts (overlapEdges d σ)).card),
          (1 / p_lo) ^ (overlapEdges d σ).card)
      atTop (nhds 0) := by
  have hp_pos : 0 < p_lo := by linarith
  let α : ℝ := 1 - (1 / 2) * Real.logb 2 (1 / p_lo)
  have hα_pos : 0 < α := by
    have hlt4 : 1 / p_lo < 4 := by rw [div_lt_iff₀ hp_pos]; linarith
    have hlog4 : Real.logb 2 4 = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
        Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
    have hlog_lt2 : Real.logb 2 (1 / p_lo) < 2 :=
      calc Real.logb 2 (1 / p_lo) < Real.logb 2 4 := Real.logb_lt_logb (by norm_num) (by positivity) hlt4
        _ = 2 := hlog4
    simp only [α]; linarith
  let C₀ : ℝ := 4 * Real.exp 3 / p_lo
  have hC₀_pos : 0 < C₀ := by positivity
  -- Use squeeze theorem with upper bound (2 : ℝ) ^ (-(d : ℝ)) eventually!
  have hupper_tendsto : Tendsto (fun d : ℕ => (2 : ℝ) ^ (-(d : ℝ))) atTop (nhds 0) := by
    have h := tendsto_pow_div_two_rpow 0 (c := 1) zero_lt_one
    refine h.congr fun d => ?_
    rw [pow_zero, one_mul, Real.rpow_neg (by norm_num), one_div]
  refine squeeze_zero' (Eventually.of_forall fun d => by positivity) ?_ hupper_tendsto
  -- Show eventually for large d: tail_sum d ≤ 2^(-d)
  have h1 : ∀ᶠ d : ℕ in atTop, 2 * Real.exp 1 * (d : ℝ) ^ 3 / (2 : ℝ) ^ (α * (d : ℝ)) ≤
      (2 : ℝ) ^ (-(α / 2) * (d : ℝ)) := by
    have hlim := tendsto_pow_div_two_rpow 3 (c := α / 2) (by linarith)
    have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (2 * Real.exp 1) by positivity))
    filter_upwards [hev] with d hd_lt
    have hmul : 2 * Real.exp 1 * (d : ℝ) ^ 3 ≤ (2 : ℝ) ^ ((α / 2) * (d : ℝ)) := by
      have h1 := (div_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mp hd_lt
      have hpos : (0 : ℝ) < 2 * Real.exp 1 := by positivity
      have h3 := mul_lt_mul_of_pos_left h1 hpos
      field_simp [hpos.ne'] at h3
      rw [show (d : ℝ) * α / 2 = (α / 2) * (d : ℝ) by ring] at h3
      linarith
    rw [show -(α / 2) * (d : ℝ) = -((α / 2) * (d : ℝ)) by ring, Real.rpow_neg (by norm_num),
      div_le_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
    have hsplit : (2 : ℝ) ^ (α * (d : ℝ)) =
        (2 : ℝ) ^ ((α / 2) * (d : ℝ)) * (2 : ℝ) ^ ((α / 2) * (d : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    rw [hsplit, ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos (by norm_num) _).ne', one_mul]
    exact hmul
  have h2 : ∀ᶠ d : ℕ in atTop, 8 * C₀ ≤ (d : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (Ici_mem_atTop (8 * C₀))
  have h3 : ∀ᶠ d : ℕ in atTop, 4 * (d : ℝ) + (d : ℝ) ≤ ((d : ℝ) ^ 4) / 4 := by
    filter_upwards [eventually_ge_atTop 4] with d hd
    have hdr : (4 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd
    nlinarith [sq_nonneg ((d : ℝ) - 4)]
  have h4 : ∀ᶠ d : ℕ in atTop,
      (5 * (d : ℝ) + 2 * C₀ * (d : ℝ) ^ 3) ≤ (α / 4) * (d : ℝ) ^ 5 := by
    have hbound : ∀ᶠ d : ℕ in atTop, (5 + 2 * C₀) / (α / 4) ≤ (d : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (Ici_mem_atTop ((5 + 2 * C₀) / (α / 4)))
    filter_upwards [hbound, eventually_ge_atTop 2] with d hd1 hd2
    have hdr : (2 : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hd2
    have hmul : 5 + 2 * C₀ ≤ (α / 4) * (d : ℝ) := by
      have := (div_le_iff₀ (show (0 : ℝ) < α / 4 by linarith)).mp hd1
      linarith
    have hd2_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have hd3 : (d : ℝ) ≤ (d : ℝ) ^ 3 := by nlinarith
    have hd4 : (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 4 := by nlinarith [show (0 : ℝ) ≤ (d : ℝ) ^ 3 by positivity]
    have hd5 : (d : ℝ) ^ 4 * (d : ℝ) = (d : ℝ) ^ 5 := by ring
    nlinarith [mul_le_mul_of_nonneg_right hmul (show 0 ≤ (d : ℝ) ^ 4 by positivity)]
  filter_upwards [h1, h2, h3, h4, eventually_ge_atTop 4] with d h1d h2d h3d h4d hd4
  let n := Fintype.card (QVert d)
  have hn_eq : n = 2 ^ d := card_hypercube_verts d
  -- Group σ with v(σ) ≥ d^4 by (v, c) ∈ Icc (d^4) n ×ˢ Icc 1 n
  let tailPerms := Finset.univ.filter (fun σ : Equiv.Perm (QVert d) =>
    d ^ 4 ≤ (activeVerts (overlapEdges d σ)).card)
  let vcPairs := Finset.Icc (d ^ 4) n ×ˢ Finset.Icc 1 n
  have hmaps : ∀ σ ∈ tailPerms,
      ((activeVerts (overlapEdges d σ)).card, (activeComps (overlapEdges d σ)).card) ∈ vcPairs := by
    intro σ hσ
    have hv : d ^ 4 ≤ (activeVerts (overlapEdges d σ)).card := (Finset.mem_filter.mp hσ).2
    have hv_le : (activeVerts (overlapEdges d σ)).card ≤ n := Finset.card_le_univ _
    have hAne : (activeVerts (overlapEdges d σ)).Nonempty := Finset.card_pos.mp (by
      have : 1 ≤ d ^ 4 := Nat.one_le_pow 4 d (by omega)
      omega)
    have hc1 : 1 ≤ (activeComps (overlapEdges d σ)).card := Finset.card_pos.mpr (hAne.image _)
    have hcn : (activeComps (overlapEdges d σ)).card ≤ n :=
      Finset.card_image_le.trans hv_le
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨hv, hv_le⟩, ⟨hc1, hcn⟩⟩
  have hsplit : (1 / (n.factorial : ℝ)) * ∑ σ ∈ tailPerms, (1 / p_lo) ^ (overlapEdges d σ).card =
      ∑ vc ∈ vcPairs, (1 / (n.factorial : ℝ)) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (QVert d) =>
            (activeVerts (overlapEdges d σ)).card = vc.1 ∧
            (activeComps (overlapEdges d σ)).card = vc.2),
          (1 / p_lo) ^ (overlapEdges d σ).card := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_congr rfl fun vc hvc => ?_
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext σ
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hvc
    simp only [tailPerms, Finset.mem_filter, Finset.mem_univ, true_and, Prod.ext_iff]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩
  rw [hsplit]
  -- Bound each (v, c) ∈ vcPairs by (2 : ℝ) ^ (-3 * (d : ℝ))
  have hterm_le : ∀ vc ∈ vcPairs,
      (1 / (n.factorial : ℝ)) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (QVert d) =>
            (activeVerts (overlapEdges d σ)).card = vc.1 ∧
            (activeComps (overlapEdges d σ)).card = vc.2),
          (1 / p_lo) ^ (overlapEdges d σ).card ≤
      (2 : ℝ) ^ (-3 * (d : ℝ)) := by
    intro ⟨v, c⟩ hvc
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hvc
    by_cases h2cv : 2 * c ≤ v
    · have hbase := tail_vc_term_le d v c (by omega) hvc.2.1 h2cv hvc.1.2 hp_lo hp_le1
      refine hbase.trans ?_
      let k := v - 2 * c
      have hC_eq : 4 * Real.exp 3 * (d : ℝ) ^ 3 / p_lo = C₀ * (d : ℝ) ^ 3 := by simp only [C₀]; ring
      rw [hC_eq]
      have hk_fac : (2 * Real.exp 1 * (d : ℝ) ^ 3 / (2 : ℝ) ^ (α * (d : ℝ))) ^ k ≤
          (2 : ℝ) ^ (-(α / 2) * (d : ℝ) * (k : ℝ)) := by
        calc (2 * Real.exp 1 * (d : ℝ) ^ 3 / (2 : ℝ) ^ (α * (d : ℝ))) ^ k
            ≤ ((2 : ℝ) ^ (-(α / 2) * (d : ℝ))) ^ k :=
              pow_le_pow_left₀ (by positivity) h1d k
          _ = (2 : ℝ) ^ (-(α / 2) * (d : ℝ) * (k : ℝ)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have hn2_eq : (n : ℝ) ^ 2 = (2 : ℝ) ^ (2 * (d : ℝ)) := by
        rw [hn_eq, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, ← Real.rpow_natCast]
        congr 1; push_cast; ring
      by_cases hc_big : ((d : ℝ) ^ 4) / 4 ≤ (c : ℝ)
      · -- Case A: c ≥ d^4 / 4 => (C₀ d^3 / c)^c ≤ (1/2)^c ≤ 2^(-d^4/4), and k-factor ≤ 1
        have hfrac : C₀ * (d : ℝ) ^ 3 / (c : ℝ) ≤ (1 : ℝ) / 2 := by
          have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [div_le_div_iff₀ hc_pos (by norm_num)]
          have hd3_pos : (0 : ℝ) ≤ (d : ℝ) ^ 3 := by positivity
          have : 8 * C₀ * (d : ℝ) ^ 3 ≤ (d : ℝ) ^ 4 := by
            have := mul_le_mul_of_nonneg_right h2d hd3_pos
            linarith [show (d : ℝ) * (d : ℝ) ^ 3 = (d : ℝ) ^ 4 by ring]
          linarith
        have hcfac : (C₀ * (d : ℝ) ^ 3 / (c : ℝ)) ^ c ≤ (2 : ℝ) ^ (-(((d : ℝ) ^ 4) / 4)) := by
          calc (C₀ * (d : ℝ) ^ 3 / (c : ℝ)) ^ c
              ≤ ((1 : ℝ) / 2) ^ c := pow_le_pow_left₀ (by positivity) hfrac c
            _ = (2 : ℝ) ^ (-(c : ℝ)) := by
                rw [one_div, inv_pow, ← Real.rpow_natCast, Real.rpow_neg (by norm_num)]
            _ ≤ (2 : ℝ) ^ (-(((d : ℝ) ^ 4) / 4)) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have hk_le1 : (2 : ℝ) ^ (-(α / 2) * (d : ℝ) * (k : ℝ)) ≤ 1 := by
          have : -(α / 2) * (d : ℝ) * (k : ℝ) ≤ 0 := by
            have : 0 ≤ (α / 2) * (d : ℝ) * (k : ℝ) := by positivity
            linarith
          exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) this
        calc (n : ℝ) ^ 2 * (C₀ * (d : ℝ) ^ 3 / (c : ℝ)) ^ c *
              (2 * Real.exp 1 * (d : ℝ) ^ 3 / (2 : ℝ) ^ (α * (d : ℝ))) ^ k
            ≤ (2 : ℝ) ^ (2 * (d : ℝ)) * (2 : ℝ) ^ (-(((d : ℝ) ^ 4) / 4)) * 1 := by
              rw [hn2_eq]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hcfac (by positivity))
                (hk_fac.trans hk_le1) (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (2 * (d : ℝ) - ((d : ℝ) ^ 4) / 4) := by
              rw [mul_one, ← Real.rpow_add (by norm_num)]; congr 1
          _ ≤ (2 : ℝ) ^ (-3 * (d : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      · -- Case B: c < d^4 / 4 => k = v - 2c ≥ d^4 / 2, while c-factor ≤ exp(C₀ d^3) ≤ 2^(2 C₀ d^3)
        push Not at hc_big
        have hk_big : ((d : ℝ) ^ 4) / 2 ≤ (k : ℝ) := by
          have hv_r : (d : ℝ) ^ 4 ≤ (v : ℝ) := by exact_mod_cast hvc.1.1
          have hk_r : (k : ℝ) = (v : ℝ) - 2 * (c : ℝ) := by
            simp only [k]; rw [Nat.cast_sub h2cv, Nat.cast_mul, Nat.cast_ofNat]
          linarith
        have hcfac : (C₀ * (d : ℝ) ^ 3 / (c : ℝ)) ^ c ≤ (2 : ℝ) ^ (2 * C₀ * (d : ℝ) ^ 3) := by
          have h1 := div_pow_le_exp (x := C₀ * (d : ℝ) ^ 3) (by positivity) hvc.2.1
          refine h1.trans ?_
          have he_le_4 : Real.exp 1 ≤ (2 : ℝ) ^ (2 : ℝ) := by
            have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
          have h2 : Real.exp (C₀ * (d : ℝ) ^ 3) = (Real.exp 1) ^ (C₀ * (d : ℝ) ^ 3) := by
            rw [← Real.exp_mul, one_mul]
          rw [h2, show (2 : ℝ) ^ (2 * C₀ * (d : ℝ) ^ 3) = ((2 : ℝ) ^ (2 : ℝ)) ^ (C₀ * (d : ℝ) ^ 3) by
            rw [← Real.rpow_mul (by norm_num)]; congr 1; ring]
          exact Real.rpow_le_rpow (Real.exp_pos 1).le he_le_4 (by positivity)
        have hk_decay : (2 : ℝ) ^ (-(α / 2) * (d : ℝ) * (k : ℝ)) ≤
            (2 : ℝ) ^ (-(α / 4) * (d : ℝ) ^ 5) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hmul := mul_le_mul_of_nonneg_left hk_big (show 0 ≤ (α / 2) * (d : ℝ) by positivity)
          have heq : (α / 2) * (d : ℝ) * (((d : ℝ) ^ 4) / 2) = (α / 4) * (d : ℝ) ^ 5 := by ring
          linarith
        calc (n : ℝ) ^ 2 * (C₀ * (d : ℝ) ^ 3 / (c : ℝ)) ^ c *
              (2 * Real.exp 1 * (d : ℝ) ^ 3 / (2 : ℝ) ^ (α * (d : ℝ))) ^ k
            ≤ (2 : ℝ) ^ (2 * (d : ℝ)) * (2 : ℝ) ^ (2 * C₀ * (d : ℝ) ^ 3) *
                (2 : ℝ) ^ (-(α / 4) * (d : ℝ) ^ 5) := by
              rw [hn2_eq]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hcfac (by positivity))
                (hk_fac.trans hk_decay) (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (2 * (d : ℝ) + 2 * C₀ * (d : ℝ) ^ 3 - (α / 4) * (d : ℝ) ^ 5) := by
              rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]; congr 1; ring
          _ ≤ (2 : ℝ) ^ (-3 * (d : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    · -- No permutation can have 2 * c > v (every active component has size ≥ 2)
      have hempty : Finset.univ.filter (fun σ : Equiv.Perm (QVert d) =>
          (activeVerts (overlapEdges d σ)).card = v ∧
          (activeComps (overlapEdges d σ)).card = c) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro σ hσ
        rw [Finset.mem_filter] at hσ
        have hFsub : overlapEdges d σ ⊆ (hypercube d).edgeFinset := Finset.filter_subset _ _
        have h2le : 2 * (activeComps (overlapEdges d σ)).card ≤ (activeVerts (overlapEdges d σ)).card := by
          rw [← sum_card_activeComps hFsub]
          calc 2 * (activeComps (overlapEdges d σ)).card
              = ∑ _C ∈ activeComps (overlapEdges d σ), 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ C ∈ activeComps (overlapEdges d σ), C.card :=
                Finset.sum_le_sum fun C hC => two_le_card_of_mem_activeComps hFsub hC
        omega
      rw [hempty, Finset.sum_empty, mul_zero]
      positivity
  -- Sum over at most n^2 = 2^(2d) pairs in vcPairs
  calc ∑ vc ∈ vcPairs, _ ≤ ∑ _vc ∈ vcPairs, (2 : ℝ) ^ (-3 * (d : ℝ)) := Finset.sum_le_sum hterm_le
    _ = (vcPairs.card : ℝ) * (2 : ℝ) ^ (-3 * (d : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (2 * (d : ℝ)) * (2 : ℝ) ^ (-3 * (d : ℝ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hcard : vcPairs.card ≤ n * n := by
          simp only [vcPairs, Finset.card_product, Nat.card_Icc]
          have hd4_ge1 : 1 ≤ d ^ 4 := Nat.one_le_pow 4 d (by omega)
          exact Nat.mul_le_mul (by omega) (by omega)
        have hcard_r : (vcPairs.card : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast hcard
        have hn2 : (n : ℝ) * (n : ℝ) = (2 : ℝ) ^ (2 * (d : ℝ)) := by
          rw [hn_eq, Nat.cast_pow, Nat.cast_ofNat, ← pow_add, ← Real.rpow_natCast]
          congr 1; push_cast; ring
        linarith
    _ = (2 : ℝ) ^ (-(d : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring

end TailRegime

section MainGnmTheorem

/-- **Main Uniform-Model Theorem (`G(2^d, M)` contains `Q_d` w.h.p. for every `p₀ > 1/4`)**:
For any `p₀ ∈ (1/4, 1)`, letting `M(d) = ⌊p₀ * C(2^d, 2)⌋`,
`probGnm d (M d) (fun G => (hypercube d).IsContained G) → 1` as `d → ∞`. -/
theorem tendsto_probGnm_hypercube_one {p₀ : ℝ} (hp₀ : (1 : ℝ) / 4 < p₀) (hp₀_lt1 : p₀ < 1) :
    Tendsto (fun d : ℕ =>
      probGnm d (Nat.floor (p₀ * (totalPairs d : ℝ))) (fun G => (hypercube d).IsContained G))
      atTop (nhds 1) := by
  have hp₀_pos : 0 < p₀ := by linarith
  let p_lo : ℝ := (1 / 4 + p₀) / 2
  have hp_lo_gt : (1 : ℝ) / 4 < p_lo := by simp only [p_lo]; linarith
  have hp_lo_lt : p_lo < p₀ := by simp only [p_lo]; linarith
  have hp_lo_le1 : p_lo ≤ 1 := by linarith
  -- Upper bound on probGnm is always 1 (eventually when M ≤ N)
  -- Lower bound is 1 / R_avg(d), so it suffices to show eventually R_avg(d) ≤ U(d) with U(d) → 1!
  let M_of (d : ℕ) : ℕ := Nat.floor (p₀ * (totalPairs d : ℝ))
  -- Asymptotic helper: n = 2^d dominates polynomials in d
  have h_d4_lt_n : ∀ᶠ d : ℕ in atTop, d ^ 4 < Fintype.card (QVert d) := by
    have hlim := tendsto_pow_div_two_rpow 4 (c := 1) zero_lt_one
    filter_upwards [hlim.eventually (gt_mem_nhds zero_lt_one)] with d hd
    have hlt : (d : ℝ) ^ 4 < (2 : ℝ) ^ (d : ℝ) := by
      have := (div_lt_one (Real.rpow_pos_of_pos (by norm_num) (1 * (d : ℝ)))).mp hd
      simpa [one_mul] using this
    rw [card_hypercube_verts]
    exact_mod_cast (by simpa [Real.rpow_natCast] using hlt : ((d ^ 4 : ℕ) : ℝ) < ((2 ^ d : ℕ) : ℝ))
  have h_dom : ∀ᶠ d : ℕ in atTop, 2 * ((d : ℝ) ^ 7) ≤ (2 : ℝ) ^ (d / 4) := by
    have hlim := tendsto_pow_div_two_rpow 7 (c := 1 / 4) (by norm_num)
    filter_upwards [hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with d hd
    have hlt : (d : ℝ) ^ 7 < (1 / 4) * (2 : ℝ) ^ ((1 / 4 : ℝ) * (d : ℝ)) :=
      (div_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mp hd
    have hfloor : (1 / 4 : ℝ) * (d : ℝ) - 1 ≤ ((d / 4 : ℕ) : ℝ) := by
      have hnat : d < 4 * (d / 4) + 4 := by omega
      have hreal : (d : ℝ) < 4 * ((d / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast hnat
      linarith
    have hpow : (2 : ℝ) ^ ((1 / 4 : ℝ) * (d : ℝ)) / 2 ≤ (2 : ℝ) ^ (d / 4) := by
      have h1 : (2 : ℝ) ^ ((1 / 4 : ℝ) * (d : ℝ) - 1) ≤ (2 : ℝ) ^ ((d / 4 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hfloor
      rw [Real.rpow_natCast] at h1
      rw [Real.rpow_sub (by norm_num), Real.rpow_one] at h1
      exact h1
    linarith
  -- Key asymptotic ratios: m / N → 0, d^8 / (n - d^4) → 0, and (d^2/2)*q - m*δ → 0!
  have h_m_div_N : Tendsto (fun d : ℕ =>
      ((hypercube d).edgeFinset.card : ℝ) / (totalPairs d : ℝ)) atTop (nhds 0) := by
    have hlim := (tendsto_pow_div_two_rpow 1 (c := 1) zero_lt_one).const_mul 2
    rw [mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun d => by positivity) ?_ hlim
    filter_upwards [eventually_ge_atTop 2] with d hd
    have hn_eq : Fintype.card (QVert d) = 2 ^ d := card_hypercube_verts d
    have hn_ge4 : 4 ≤ Fintype.card (QVert d) := by
      rw [hn_eq]; exact le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hd)
    have h2m : 2 * (hypercube d).edgeFinset.card = d * Fintype.card (QVert d) := by
      have := two_mul_hypercube_edgeFinset_card d; simpa [hn_eq] using this
    have h2N : 2 * totalPairs d = Fintype.card (QVert d) * (Fintype.card (QVert d) - 1) := by
      simp only [totalPairs, Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
    have hN_pos : (0 : ℝ) < (totalPairs d : ℝ) := by
      have h12 : 12 ≤ Fintype.card (QVert d) * (Fintype.card (QVert d) - 1) :=
        Nat.mul_le_mul hn_ge4 (show 3 ≤ Fintype.card (QVert d) - 1 by omega)
      exact Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (Fintype.card (QVert d) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_r : ((hypercube d).edgeFinset.card : ℝ) = (d : ℝ) * (Fintype.card (QVert d) : ℝ) / 2 := by
      have : (2 : ℝ) * ((hypercube d).edgeFinset.card : ℝ) = (d : ℝ) * (Fintype.card (QVert d) : ℝ) := by
        exact_mod_cast h2m
      linarith
    have hN_r : (totalPairs d : ℝ) = (Fintype.card (QVert d) : ℝ) * ((Fintype.card (QVert d) : ℝ) - 1) / 2 := by
      have : (2 : ℝ) * (totalPairs d : ℝ) =
          (Fintype.card (QVert d) : ℝ) * ((Fintype.card (QVert d) - 1 : ℕ) : ℝ) := by
        exact_mod_cast h2N
      rw [Nat.cast_sub (by omega), Nat.cast_one] at this
      linarith
    have hhalf : (Fintype.card (QVert d) : ℝ) / 2 ≤ (Fintype.card (QVert d) : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (Fintype.card (QVert d) : ℝ) := by exact_mod_cast hn_ge4
      linarith
    rw [hm_r, hN_r, div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0),
      mul_comm (d : ℝ), mul_div_mul_left _ _ hn_pos.ne']
    have hpow2 : (2 : ℝ) ^ (1 * (d : ℝ)) = (Fintype.card (QVert d) : ℝ) := by
      rw [one_mul, Real.rpow_natCast, hn_eq, Nat.cast_pow, Nat.cast_ofNat]
    rw [hpow2, pow_one]
    calc (d : ℝ) / ((Fintype.card (QVert d) : ℝ) - 1)
        ≤ (d : ℝ) / ((Fintype.card (QVert d) : ℝ) / 2) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by linarith) hhalf
      _ = 2 * ((d : ℝ) / (Fintype.card (QVert d) : ℝ)) := by ring
  -- Helper: d^3 / n → 0 and d^8 / (n - d^4) → 0
  have h_d3_div_n : Tendsto (fun d : ℕ => (d : ℝ) ^ 3 / (Fintype.card (QVert d) : ℝ)) atTop (nhds 0) := by
    refine (tendsto_pow_div_two_rpow 3 (c := 1) zero_lt_one).congr fun d => ?_
    rw [one_mul, Real.rpow_natCast, card_hypercube_verts, Nat.cast_pow, Nat.cast_ofNat]
  have h_B2_div : Tendsto (fun d : ℕ =>
      ((d ^ 4 : ℕ) : ℝ) ^ 2 / ((Fintype.card (QVert d) - d ^ 4 : ℕ) : ℝ)) atTop (nhds 0) := by
    have hlim := (tendsto_pow_div_two_rpow 8 (c := 1) zero_lt_one).const_mul 2
    rw [mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun d => by positivity) ?_ hlim
    have hhalf_n : ∀ᶠ d : ℕ in atTop, 2 * d ^ 4 ≤ Fintype.card (QVert d) := by
      have h := tendsto_pow_div_two_rpow 4 (c := 1) zero_lt_one
      filter_upwards [h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with d hd
      have h1 : (d : ℝ) ^ 4 < (1 / 2) * (2 : ℝ) ^ (1 * (d : ℝ)) :=
        (div_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)).mp hd
      rw [one_mul, Real.rpow_natCast] at h1
      rw [card_hypercube_verts]
      have h2 : ((2 * d ^ 4 : ℕ) : ℝ) ≤ ((2 ^ d : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast h2
    filter_upwards [hhalf_n, eventually_ge_atTop 2] with d h2d4 hd2
    have hn_pos : (0 : ℝ) < (Fintype.card (QVert d) : ℝ) := by
      rw [card_hypercube_verts]; positivity
    have hsub_ge : (Fintype.card (QVert d) : ℝ) / 2 ≤ ((Fintype.card (QVert d) - d ^ 4 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      have h1 : ((d ^ 4 : ℕ) : ℝ) ≤ (Fintype.card (QVert d) : ℝ) / 2 := by
        have : (2 : ℝ) * ((d ^ 4 : ℕ) : ℝ) ≤ (Fintype.card (QVert d) : ℝ) := by exact_mod_cast h2d4
        linarith
      linarith
    have hpow8 : ((d ^ 4 : ℕ) : ℝ) ^ 2 = (d : ℝ) ^ 8 := by push_cast; ring
    have hpow2 : (2 : ℝ) ^ (1 * (d : ℝ)) = (Fintype.card (QVert d) : ℝ) := by
      rw [one_mul, Real.rpow_natCast, card_hypercube_verts, Nat.cast_pow, Nat.cast_ofNat]
    rw [hpow8, hpow2]
    calc (d : ℝ) ^ 8 / ((Fintype.card (QVert d) - d ^ 4 : ℕ) : ℝ)
        ≤ (d : ℝ) ^ 8 / ((Fintype.card (QVert d) : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hsub_ge
      _ = 2 * ((d : ℝ) ^ 8 / (Fintype.card (QVert d) : ℝ)) := by ring
  -- Non-matching error term tends to 0: d^8 * (2 d^7 / 2^(d/4))^3 → 0
  have h_nm_err : Tendsto (fun d : ℕ =>
      (d : ℝ) ^ 8 * (2 * (d : ℝ) ^ 7 / (2 : ℝ) ^ (d / 4)) ^ 3) atTop (nhds 0) := by
    have hlim := (tendsto_pow_div_two_rpow 29 (c := 3 / 4) (by norm_num)).const_mul 64
    rw [mul_zero] at hlim
    refine squeeze_zero' (Eventually.of_forall fun d => by positivity) ?_ hlim
    filter_upwards [eventually_ge_atTop 4] with d hd
    have hfloor : (1 / 4 : ℝ) * (d : ℝ) - 1 ≤ ((d / 4 : ℕ) : ℝ) := by
      have hnat : d < 4 * (d / 4) + 4 := by omega
      have hreal : (d : ℝ) < 4 * ((d / 4 : ℕ) : ℝ) + 4 := by exact_mod_cast hnat
      linarith
    have hpow : (2 : ℝ) ^ ((3 / 4 : ℝ) * (d : ℝ)) / 8 ≤ ((2 : ℝ) ^ (d / 4)) ^ 3 := by
      have h1 : (2 : ℝ) ^ ((1 / 4 : ℝ) * (d : ℝ) - 1) ≤ (2 : ℝ) ^ (d / 4) := by
        simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le (by norm_num) hfloor
      calc (2 : ℝ) ^ ((3 / 4 : ℝ) * (d : ℝ)) / 8
          = ((2 : ℝ) ^ ((1 / 4 : ℝ) * (d : ℝ) - 1)) ^ 3 := by
            rw [Real.rpow_sub (by norm_num), Real.rpow_one, div_pow, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num)]
            norm_num; congr 1; ring
        _ ≤ ((2 : ℝ) ^ (d / 4)) ^ 3 := pow_le_pow_left₀ (by positivity) h1 3
    rw [div_pow, mul_pow, ← pow_mul]
    calc (d : ℝ) ^ 8 * (2 ^ 3 * (d : ℝ) ^ (7 * 3) / ((2 : ℝ) ^ (d / 4)) ^ 3)
        = 8 * (d : ℝ) ^ 29 / ((2 : ℝ) ^ (d / 4)) ^ 3 := by ring
      _ ≤ 8 * (d : ℝ) ^ 29 / ((2 : ℝ) ^ ((3 / 4 : ℝ) * (d : ℝ)) / 8) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
      _ = 64 * ((d : ℝ) ^ 29 / (2 : ℝ) ^ ((3 / 4 : ℝ) * (d : ℝ))) := by ring
  -- Cancellation exponent: ((d^2 / 2) * q(d) - m(d) * δ(d)) ≤ O(d^3 / n) → 0
  let δ_of (d : ℕ) : ℝ :=
    (((hypercube d).edgeFinset.card : ℝ) * ((totalPairs d - M_of d : ℕ) : ℝ)) /
      ((totalPairs d : ℝ) * (M_of d : ℝ))
  let q_of (d : ℕ) : ℝ :=
    Real.exp (δ_of d) *
      (((totalPairs d - (hypercube d).edgeFinset.card : ℕ) : ℝ) /
        ((M_of d - (hypercube d).edgeFinset.card : ℕ) : ℝ)) - 1
  -- Helper: totalPairs d → ∞ as d → ∞
  have h_N_atTop : Tendsto (fun d : ℕ => (totalPairs d : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop 2] with d hd
    have hn_eq : Fintype.card (QVert d) = 2 ^ d := card_hypercube_verts d
    have h2N : 2 * totalPairs d = Fintype.card (QVert d) * (Fintype.card (QVert d) - 1) := by
      simp only [totalPairs, Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd
    have hn_ge4 : 4 ≤ Fintype.card (QVert d) := by
      rw [hn_eq]; exact le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hd)
    have hd_le_n : d ≤ Fintype.card (QVert d) := by
      rw [hn_eq]; exact (Nat.lt_two_pow_self).le
    have hle : d ≤ totalPairs d := by
      have : 2 * d ≤ 2 * totalPairs d := by
        rw [h2N]
        calc 2 * d ≤ 2 * Fintype.card (QVert d) := Nat.mul_le_mul_left 2 hd_le_n
          _ ≤ (Fintype.card (QVert d) - 1) * Fintype.card (QVert d) := Nat.mul_le_mul_right _ (by omega)
          _ = Fintype.card (QVert d) * (Fintype.card (QVert d) - 1) := mul_comm _ _
      omega
    exact_mod_cast hle
  -- Establish key eventual inequalities on M_of d, δ_of d, q_of d
  have h_events : ∀ᶠ d : ℕ in atTop,
      1 ≤ d ∧
      2 * (hypercube d).edgeFinset.card ≤ M_of d ∧
      (hypercube d).edgeFinset.card < M_of d ∧
      M_of d ≤ totalPairs d ∧
      p_lo ≤ ((M_of d - (hypercube d).edgeFinset.card : ℕ) : ℝ) /
        ((totalPairs d - (hypercube d).edgeFinset.card : ℕ) : ℝ) ∧
      0 ≤ q_of d ∧
      1 + q_of d ≤ 4 ∧
      ((d : ℝ) ^ 2 / 2) * q_of d - ((hypercube d).edgeFinset.card : ℝ) * δ_of d ≤
        (16 / p_lo ^ 2) * ((d : ℝ) ^ 3 / (Fintype.card (QVert d) : ℝ)) := by
    have h_p_lo_pos : 0 < p_lo := by linarith
    let δ_max : ℝ := min (1 / 2) (Real.log (4 * p_lo))
    have hδ_max_pos : 0 < δ_max := by
      apply lt_min (by norm_num)
      exact Real.log_pos (by linarith)
    let ε : ℝ := min (min ((p₀ - p_lo) / 4) (p₀ / 8)) (min (1 / 4) (δ_max * p_lo / 2))
    have hε_pos : 0 < ε := by
      apply lt_min (lt_min (by linarith) (by linarith)) (lt_min (by norm_num) (by positivity))
    have hN_big := h_N_atTop.eventually (Ici_mem_atTop (1 / ε))
    have hmN_small := h_m_div_N.eventually (gt_mem_nhds hε_pos)
    filter_upwards [eventually_ge_atTop 4, hN_big, hmN_small] with d hd4 hNd hmNd
    let n := Fintype.card (QVert d)
    let m := (hypercube d).edgeFinset.card
    let N := totalPairs d
    let M := M_of d
    have hn_eq : n = 2 ^ d := card_hypercube_verts d
    have hn_ge16 : 16 ≤ n := by
      rw [hn_eq]; exact le_trans (by norm_num : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) hd4)
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by positivity) hNd
    have hinvN : 1 / (N : ℝ) ≤ ε := by
      rw [div_le_iff₀ hN_pos]
      have := (div_le_iff₀ hε_pos).mp hNd
      linarith
    have hmN_le : (m : ℝ) / (N : ℝ) ≤ ε := hmNd.le
    have hε_1 : ε ≤ (p₀ - p_lo) / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hε_2 : ε ≤ p₀ / 8 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hε_3 : ε ≤ 1 / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hε_4 : ε ≤ δ_max * p_lo / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hM_le_p0N : (M : ℝ) ≤ p₀ * (N : ℝ) := Nat.floor_le (mul_nonneg hp₀_pos.le (Nat.cast_nonneg N))
    have hM_gt : p₀ * (N : ℝ) - 1 < (M : ℝ) := by
      have := Nat.lt_floor_add_one (p₀ * (N : ℝ))
      linarith only [this]
    have hMN_r : (M : ℝ) ≤ (N : ℝ) := hM_le_p0N.trans (by
      have := mul_le_mul_of_nonneg_right hp₀_lt1.le (Nat.cast_nonneg N); linarith only [this])
    have hMN : M ≤ N := by exact_mod_cast hMN_r
    have hm_lt : (m : ℝ) ≤ ε * (N : ℝ) := (div_le_iff₀ hN_pos).mp hmN_le
    have h1_le : (1 : ℝ) ≤ ε * (N : ℝ) := (div_le_iff₀ hN_pos).mp hinvN
    have hM_ge : (p₀ - ε) * (N : ℝ) ≤ (M : ℝ) := by
      have : (p₀ - ε) * (N : ℝ) = p₀ * (N : ℝ) - ε * (N : ℝ) := by ring
      linarith only [this, hM_gt, h1_le]
    have h2mM_r : 2 * (m : ℝ) ≤ (M : ℝ) := by
      have h1 : 2 * ε ≤ p₀ - ε := by linarith only [hε_2, hp₀_pos]
      have h2 := mul_le_mul_of_nonneg_right h1 hN_pos.le
      linarith only [h2, hm_lt, hM_ge]
    have h2mM : 2 * m ≤ M := by exact_mod_cast h2mM_r
    have hm_pos : 0 < m := by
      have h2m := two_mul_hypercube_edgeFinset_card d
      have : 0 < d * 2 ^ d := by positivity
      omega
    have hmM : m < M := by omega
    have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hMm_pos : (0 : ℝ) < ((M - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hp1_ge : p_lo ≤ ((M - m : ℕ) : ℝ) / ((N - m : ℕ) : ℝ) := by
      rw [le_div_iff₀ hNm_pos, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      have h1 : p_lo + 2 * ε ≤ p₀ := by linarith only [hε_1, hp_lo_lt]
      have h2 := mul_le_mul_of_nonneg_right h1 hN_pos.le
      have h3 : 0 ≤ p_lo * (m : ℝ) := mul_nonneg h_p_lo_pos.le (Nat.cast_nonneg m)
      linarith only [h2, h3, hm_lt, hM_ge]
    have hM_ge_plo : p_lo * (N : ℝ) ≤ (M : ℝ) := by
      have h1 : p_lo ≤ p₀ - ε := by linarith only [hε_1, hp_lo_lt]
      have h2 := mul_le_mul_of_nonneg_right h1 hN_pos.le
      linarith only [h2, hM_ge]
    have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (mul_pos h_p_lo_pos hN_pos) hM_ge_plo
    have hδ_nonneg : 0 ≤ δ_of d :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    have hδ_le_mM : δ_of d ≤ (m : ℝ) / (M : ℝ) := by
      simp only [δ_of]
      have hNM_le : ((N - M : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N M)
      calc (m : ℝ) * ((N - M : ℕ) : ℝ) / ((N : ℝ) * (M : ℝ))
          ≤ (m : ℝ) * (N : ℝ) / ((N : ℝ) * (M : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hNM_le (Nat.cast_nonneg _)) (mul_nonneg hN_pos.le hM_pos.le)
        _ = (m : ℝ) / (M : ℝ) := by field_simp [hN_pos.ne', hM_pos.ne']
    have hmM_le_δmax : (m : ℝ) / (M : ℝ) ≤ δ_max := by
      calc (m : ℝ) / (M : ℝ) ≤ (m : ℝ) / (p_lo * (N : ℝ)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos h_p_lo_pos hN_pos) hM_ge_plo
        _ = ((m : ℝ) / (N : ℝ)) / p_lo := by rw [div_div, mul_comm]
        _ ≤ ε / p_lo := div_le_div_of_nonneg_right hmN_le h_p_lo_pos.le
        _ ≤ δ_max := by
            rw [div_le_iff₀ h_p_lo_pos]
            have hmul_pos : 0 < δ_max * p_lo := mul_pos hδ_max_pos h_p_lo_pos
            linarith only [hε_4, hmul_pos]
    have hδ_le_δmax : δ_of d ≤ δ_max := hδ_le_mM.trans hmM_le_δmax
    have hδ_le_half : δ_of d ≤ 1 / 2 := hδ_le_δmax.trans (min_le_left _ _)
    have h1q_ge1 : 1 ≤ 1 + q_of d := by
      simp only [q_of, add_sub_cancel]
      have hexp1 : 1 ≤ Real.exp (δ_of d) := Real.one_le_exp hδ_nonneg
      have hrat1 : 1 ≤ ((N - m : ℕ) : ℝ) / ((M - m : ℕ) : ℝ) :=
        (one_le_div hMm_pos).mpr (Nat.cast_le.mpr (by omega))
      exact one_le_mul_of_one_le_of_one_le hexp1 hrat1
    have h1q_le4 : 1 + q_of d ≤ 4 := by
      simp only [q_of, add_sub_cancel]
      have hexp_le : Real.exp (δ_of d) ≤ 4 * p_lo := by
        calc Real.exp (δ_of d) ≤ Real.exp δ_max := Real.exp_le_exp.mpr hδ_le_δmax
          _ ≤ Real.exp (Real.log (4 * p_lo)) := Real.exp_le_exp.mpr (min_le_right _ _)
          _ = 4 * p_lo := Real.exp_log (by linarith only [hp_lo_gt])
      have hrat_le : ((N - m : ℕ) : ℝ) / ((M - m : ℕ) : ℝ) ≤ 1 / p_lo := by
        rw [div_le_div_iff₀ hMm_pos h_p_lo_pos, one_mul]
        have := (le_div_iff₀ hNm_pos).mp hp1_ge
        linarith only [this]
      calc Real.exp (δ_of d) * (((N - m : ℕ) : ℝ) / ((M - m : ℕ) : ℝ))
          ≤ (4 * p_lo) * (1 / p_lo) :=
            mul_le_mul hexp_le hrat_le (div_nonneg hNm_pos.le hMm_pos.le) (by linarith only [hp_lo_gt])
        _ = 4 := by field_simp [h_p_lo_pos.ne']
    -- Cancellation bound: (d^2 / 2) * q_of d - m * δ_of d ≤ (16 / p_lo^2) * (d^3 / n)
    have hcancel : ((d : ℝ) ^ 2 / 2) * q_of d - (m : ℝ) * δ_of d ≤
        (16 / p_lo ^ 2) * ((d : ℝ) ^ 3 / (n : ℝ)) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have h2m : (2 : ℝ) * (m : ℝ) = (d : ℝ) * (n : ℝ) := by
        have := two_mul_hypercube_edgeFinset_card d
        have : 2 * m = d * n := by simpa [m, n, hn_eq] using this
        exact_mod_cast this
      have h2N : (2 : ℝ) * (N : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        have hnat : 2 * N = n * (n - 1) := by
          simp only [N, Nat.choose_two_right]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
        have hcast : (2 : ℝ) * (N : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        rwa [Nat.cast_sub (by omega), Nat.cast_one] at hcast
      have hm2_div_N : ((d : ℝ) ^ 2 / 2) ≤ (m : ℝ) ^ 2 / (N : ℝ) := by
        rw [le_div_iff₀ hN_pos]
        have h1 : (m : ℝ) ^ 2 = (d : ℝ) ^ 2 * (n : ℝ) ^ 2 / 4 := by
          have : (2 * (m : ℝ)) ^ 2 = ((d : ℝ) * (n : ℝ)) ^ 2 := by rw [h2m]
          linarith only [this]
        have h2 : (N : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
          have : (2 : ℝ) * (N : ℝ) = (n : ℝ) ^ 2 - (n : ℝ) := by linarith only [h2N]
          linarith only [this, hn_pos]
        have h3 := mul_le_mul_of_nonneg_left h2 (div_nonneg (sq_nonneg (d : ℝ)) (by norm_num : (0 : ℝ) ≤ 2))
        linarith only [h1, h3]
      have hmδ_ge : ((d : ℝ) ^ 2 / 2) * ((N : ℝ) / (M : ℝ) - 1) ≤ (m : ℝ) * δ_of d := by
        have h1 : (m : ℝ) * δ_of d = ((m : ℝ) ^ 2 / (N : ℝ)) * ((N : ℝ) / (M : ℝ) - 1) := by
          change (m : ℝ) * ((m : ℝ) * ((N - M : ℕ) : ℝ) / ((N : ℝ) * (M : ℝ))) =
            ((m : ℝ) ^ 2 / (N : ℝ)) * ((N : ℝ) / (M : ℝ) - 1)
          rw [Nat.cast_sub hMN]
          field_simp [hN_pos.ne', hM_pos.ne']
        rw [h1]
        have hNM1 : 0 ≤ (N : ℝ) / (M : ℝ) - 1 := by
          rw [sub_nonneg, one_le_div hM_pos]; exact hMN_r
        exact mul_le_mul_of_nonneg_right hm2_div_N hNM1
      -- Bound (1 + q_of d) - N / M ≤ (4 / p_lo) * (m / M)
      have hexp_δ : Real.exp (δ_of d) - 1 ≤ 2 * δ_of d := by
        have h1 : 1 - δ_of d ≤ Real.exp (-δ_of d) := by
          have := Real.add_one_le_exp (-δ_of d); linarith only [this]
        have h2 : 0 < 1 - δ_of d := by linarith only [hδ_le_half]
        have h3 : Real.exp (δ_of d) ≤ 1 / (1 - δ_of d) := by
          rw [le_div_iff₀ h2]
          have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (δ_of d)).le
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
          linarith only [this]
        have h4 : 1 / (1 - δ_of d) - 1 ≤ 2 * δ_of d := by
          rw [div_sub_one h2.ne', div_le_iff₀ h2]
          have h5 : 0 ≤ δ_of d * (1 - 2 * δ_of d) := mul_nonneg hδ_nonneg (by linarith only [hδ_le_half])
          linarith only [h5]
        linarith only [h3, h4]
      have hrat_diff : ((N - m : ℕ) : ℝ) / ((M - m : ℕ) : ℝ) - (N : ℝ) / (M : ℝ) ≤
          (2 / p_lo) * ((m : ℝ) / (M : ℝ)) := by
        have hident : ((N - m : ℕ) : ℝ) / ((M - m : ℕ) : ℝ) - (N : ℝ) / (M : ℝ) =
            (m : ℝ) * ((N - M : ℕ) : ℝ) / ((M : ℝ) * ((M - m : ℕ) : ℝ)) := by
          have hMm_sub_ne : (M : ℝ) - (m : ℝ) ≠ 0 := by
            rw [← Nat.cast_sub (by omega)]; exact hMm_pos.ne'
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub hMN]
          field_simp [hM_pos.ne', hMm_sub_ne]
          ring
        rw [hident]
        have hNm_half : (N : ℝ) / 2 ≤ ((N - m : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]
          have h1 := mul_le_mul_of_nonneg_right hε_3 hN_pos.le
          linarith only [hm_lt, h1, hN_pos]
        have hMm_ge : (p_lo / 2) * (N : ℝ) ≤ ((M - m : ℕ) : ℝ) := by
          have h1 := (le_div_iff₀ hNm_pos).mp hp1_ge
          have h2 := mul_le_mul_of_nonneg_left hNm_half h_p_lo_pos.le
          linarith only [h1, h2]
        have hnum : (m : ℝ) * ((N - M : ℕ) : ℝ) ≤ (m : ℝ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le N M)) (Nat.cast_nonneg _)
        calc (m : ℝ) * ((N - M : ℕ) : ℝ) / ((M : ℝ) * ((M - m : ℕ) : ℝ))
            ≤ (m : ℝ) * (N : ℝ) / ((M : ℝ) * ((p_lo / 2) * (N : ℝ))) :=
              div_le_div₀ (mul_nonneg (Nat.cast_nonneg _) hN_pos.le) hnum
                (mul_pos hM_pos (mul_pos (div_pos h_p_lo_pos zero_lt_two) hN_pos))
                (mul_le_mul_of_nonneg_left hMm_ge hM_pos.le)
          _ = (2 / p_lo) * ((m : ℝ) / (M : ℝ)) := by
              field_simp [hM_pos.ne', hN_pos.ne', h_p_lo_pos.ne']
      have hq_diff : q_of d - ((N : ℝ) / (M : ℝ) - 1) ≤ (4 / p_lo) * ((m : ℝ) / (M : ℝ)) := by
        have hrat_le : ((N - m : ℕ) : ℝ) / ((M - m : ℕ) : ℝ) ≤ 1 / p_lo := by
          rw [div_le_div_iff₀ hMm_pos h_p_lo_pos, one_mul]
          have := (le_div_iff₀ hNm_pos).mp hp1_ge; linarith only [this]
        have hdecomp : q_of d - ((N : ℝ) / (M : ℝ) - 1) =
            (Real.exp (δ_of d) - 1) * (((N - m : ℕ) : ℝ) / ((M - m : ℕ) : ℝ)) +
            (((N - m : ℕ) : ℝ) / ((M - m : ℕ) : ℝ) - (N : ℝ) / (M : ℝ)) := by
          simp only [q_of]; ring
        rw [hdecomp]
        have hterm1 : (Real.exp (δ_of d) - 1) * (((N - m : ℕ) : ℝ) / ((M - m : ℕ) : ℝ)) ≤
            (2 * ((m : ℝ) / (M : ℝ))) * (1 / p_lo) :=
          mul_le_mul (hexp_δ.trans (by linarith only [hδ_le_mM])) hrat_le
            (div_nonneg hNm_pos.le hMm_pos.le) (mul_nonneg zero_le_two (div_nonneg (Nat.cast_nonneg _) hM_pos.le))
        have h2eq : (2 * ((m : ℝ) / (M : ℝ))) * (1 / p_lo) + (2 / p_lo) * ((m : ℝ) / (M : ℝ)) =
            (4 / p_lo) * ((m : ℝ) / (M : ℝ)) := by ring
        linarith only [hterm1, hrat_diff, h2eq]
      have hmM_dn : (m : ℝ) / (M : ℝ) ≤ (2 / p_lo) * ((d : ℝ) / (n : ℝ)) := by
        have hmN_dn : (m : ℝ) / (N : ℝ) ≤ 2 * ((d : ℝ) / (n : ℝ)) := by
          have hhalf : (n : ℝ) / 2 ≤ (n : ℝ) - 1 := by
            have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge16
            linarith only [this]
          have h1 : (m : ℝ) / (N : ℝ) = (d : ℝ) / ((n : ℝ) - 1) := by
            have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
              have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge16
              linarith only [this]
            field_simp [hN_pos.ne', hn1_ne]
            have h3 : (2 : ℝ) * (m : ℝ) * ((n : ℝ) - 1) = (d : ℝ) * (2 * (N : ℝ)) := by
              rw [h2m, h2N]; ring
            linarith only [h3]
          rw [h1]
          calc (d : ℝ) / ((n : ℝ) - 1) ≤ (d : ℝ) / ((n : ℝ) / 2) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg d) (div_pos hn_pos zero_lt_two) hhalf
            _ = 2 * ((d : ℝ) / (n : ℝ)) := by ring
        calc (m : ℝ) / (M : ℝ) ≤ (m : ℝ) / (p_lo * (N : ℝ)) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos h_p_lo_pos hN_pos) hM_ge_plo
          _ = (1 / p_lo) * ((m : ℝ) / (N : ℝ)) := by field_simp [h_p_lo_pos.ne', hN_pos.ne']
          _ ≤ (1 / p_lo) * (2 * ((d : ℝ) / (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hmN_dn (one_div_nonneg.mpr h_p_lo_pos.le)
          _ = (2 / p_lo) * ((d : ℝ) / (n : ℝ)) := by ring
      calc ((d : ℝ) ^ 2 / 2) * q_of d - (m : ℝ) * δ_of d
          ≤ ((d : ℝ) ^ 2 / 2) * (q_of d - ((N : ℝ) / (M : ℝ) - 1)) := by linarith only [hmδ_ge]
        _ ≤ ((d : ℝ) ^ 2 / 2) * ((4 / p_lo) * ((m : ℝ) / (M : ℝ))) :=
            mul_le_mul_of_nonneg_left hq_diff (div_nonneg (sq_nonneg _) zero_le_two)
        _ ≤ ((d : ℝ) ^ 2 / 2) * ((4 / p_lo) * ((2 / p_lo) * ((d : ℝ) / (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hmM_dn (div_nonneg (by norm_num) h_p_lo_pos.le))
              (div_nonneg (sq_nonneg _) zero_le_two)
        _ = (4 / p_lo ^ 2) * ((d : ℝ) ^ 3 / (n : ℝ)) := by field_simp [h_p_lo_pos.ne', hn_pos.ne']
        _ ≤ (16 / p_lo ^ 2) * ((d : ℝ) ^ 3 / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg p_lo))
              (div_nonneg (pow_nonneg (Nat.cast_nonneg d) 3) hn_pos.le)
    exact ⟨by omega, h2mM, hmM, hMN, hp1_ge, by linarith only [h1q_ge1], h1q_le4, hcancel⟩
  -- Define explicit upper bound U(d) → 1 on the second-moment average R_avg(d)
  let tailSum (d : ℕ) : ℝ :=
    (1 / ((Fintype.card (QVert d)).factorial : ℝ)) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (QVert d) =>
          d ^ 4 ≤ (activeVerts (overlapEdges d σ)).card),
        (1 / p_lo) ^ (overlapEdges d σ).card
  let U (d : ℕ) : ℝ :=
    Real.exp (((d ^ 4 : ℕ) : ℝ) ^ 2 / ((Fintype.card (QVert d) - d ^ 4 : ℕ) : ℝ)) *
      Real.exp ((16 / p_lo ^ 2) * ((d : ℝ) ^ 3 / (Fintype.card (QVert d) : ℝ))) *
      (1 + (d : ℝ) ^ 8 * (2 * (d : ℝ) ^ 7 / (2 : ℝ) ^ (d / 4)) ^ 3) +
    tailSum d
  have hU_tendsto : Tendsto U atTop (nhds 1) := by
    have h1 : Tendsto (fun d : ℕ =>
        Real.exp (((d ^ 4 : ℕ) : ℝ) ^ 2 / ((Fintype.card (QVert d) - d ^ 4 : ℕ) : ℝ)))
        atTop (nhds 1) := by
      have h := (Real.continuous_exp.tendsto 0).comp h_B2_div
      simpa [Function.comp_def, Real.exp_zero] using h
    have h2 : Tendsto (fun d : ℕ =>
        Real.exp ((16 / p_lo ^ 2) * ((d : ℝ) ^ 3 / (Fintype.card (QVert d) : ℝ))))
        atTop (nhds 1) := by
      have hc := h_d3_div_n.const_mul (16 / p_lo ^ 2)
      rw [mul_zero] at hc
      have h := (Real.continuous_exp.tendsto 0).comp hc
      simpa [Function.comp_def, Real.exp_zero] using h
    have h3 : Tendsto (fun d : ℕ =>
        1 + (d : ℝ) ^ 8 * (2 * (d : ℝ) ^ 7 / (2 : ℝ) ^ (d / 4)) ^ 3) atTop (nhds 1) := by
      simpa using h_nm_err.const_add 1
    have h4 : Tendsto tailSum atTop (nhds 0) := tendsto_tail_sum_zero hp_lo_gt hp_lo_le1
    have hcomb := ((h1.mul h2).mul h3).add h4
    simpa [U] using hcomb
  have hinvU_tendsto : Tendsto (fun d => (1 : ℝ) / U d) atTop (nhds 1) := by
    have h := hU_tendsto.inv₀ one_ne_zero
    rw [inv_one] at h
    exact h.congr fun d => (one_div (U d)).symm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinvU_tendsto tendsto_const_nhds ?_ ?_
  · -- Eventually 1 / U d ≤ probGnm d (M_of d) (hypercube d ⊑ ·)
    filter_upwards [h_events, h_d4_lt_n, h_dom] with d hEv hBn hdom
    obtain ⟨hd1, h2mM, hmM, hMN, hp1_ge, hq0, hq4, hcancel⟩ := hEv
    let N := totalPairs d
    let m := (hypercube d).edgeFinset.card
    let n := Fintype.card (QVert d)
    let M := M_of d
    have hsm := gnm_second_moment_bound d M h2mM hMN
    set R_avg : ℝ := (1 / (n.factorial : ℝ)) *
        ∑ σ : Equiv.Perm (QVert d), gnmRatio N M m (overlapEdges d σ).card
    -- Split R_avg into v(σ) < d^4 and v(σ) ≥ d^4
    have hR_le_U : R_avg ≤ U d := by
      let Psmall := Finset.univ.filter (fun σ : Equiv.Perm (QVert d) =>
        (activeVerts (overlapEdges d σ)).card < d ^ 4)
      let Ptail := Finset.univ.filter (fun σ : Equiv.Perm (QVert d) =>
        d ^ 4 ≤ (activeVerts (overlapEdges d σ)).card)
      have hsplit_sum : ∑ σ : Equiv.Perm (QVert d), gnmRatio N M m (overlapEdges d σ).card =
          (∑ σ ∈ Psmall, gnmRatio N M m (overlapEdges d σ).card) +
          (∑ σ ∈ Ptail, gnmRatio N M m (overlapEdges d σ).card) := by
        have hdisj : Disjoint Psmall Ptail := by
          rw [Finset.disjoint_left]; intro σ h1 h2
          rw [Finset.mem_filter] at h1 h2
          exact absurd h1.2 (not_lt.mpr h2.2)
        have hunion : Psmall ∪ Ptail = Finset.univ := by
          ext σ; simp only [Psmall, Ptail, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
            true_and, iff_true]; exact lt_or_ge _ _
        rw [← Finset.sum_union hdisj, hunion]
      have hsmall_part : (1 / (n.factorial : ℝ)) *
            ∑ σ ∈ Psmall, gnmRatio N M m (overlapEdges d σ).card ≤
          Real.exp (((d ^ 4 : ℕ) : ℝ) ^ 2 / ((n - d ^ 4 : ℕ) : ℝ)) *
            Real.exp ((16 / p_lo ^ 2) * ((d : ℝ) ^ 3 / (n : ℝ))) *
            (1 + (d : ℝ) ^ 8 * (2 * (d : ℝ) ^ 7 / (2 : ℝ) ^ (d / 4)) ^ 3) := by
        have hpt : ∀ σ ∈ Psmall, gnmRatio N M m (overlapEdges d σ).card ≤
            Real.exp (-(m : ℝ) * δ_of d) * (1 + q_of d) ^ (overlapEdges d σ).card := by
          intro σ _
          have hsm_card : (overlapEdges d σ).card ≤ m :=
            Finset.card_le_card (Finset.filter_subset _ _)
          have h1 := gnmRatio_le_exp_mul_pow N M m (overlapEdges d σ).card hsm_card h2mM hmM hMN
          simpa only [δ_of, q_of, add_sub_cancel] using h1
        have hbase := small_regime_sum_le d hd1 hq0 hq4 hBn hdom
        calc (1 / (n.factorial : ℝ)) * ∑ σ ∈ Psmall, gnmRatio N M m (overlapEdges d σ).card
            ≤ (1 / (n.factorial : ℝ)) * ∑ σ ∈ Psmall,
                (Real.exp (-(m : ℝ) * δ_of d) * (1 + q_of d) ^ (overlapEdges d σ).card) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
          _ = Real.exp (-(m : ℝ) * δ_of d) *
                ((1 / (n.factorial : ℝ)) * ∑ σ ∈ Psmall, (1 + q_of d) ^ (overlapEdges d σ).card) := by
              rw [← Finset.mul_sum]; ring
          _ ≤ Real.exp (-(m : ℝ) * δ_of d) *
                (Real.exp (((d ^ 4 : ℕ) : ℝ) ^ 2 / ((n - d ^ 4 : ℕ) : ℝ)) *
                 Real.exp (((d : ℝ) ^ 2 / 2) * q_of d) *
                 (1 + (d : ℝ) ^ 8 * (2 * (d : ℝ) ^ 7 / (2 : ℝ) ^ (d / 4)) ^ 3)) :=
              mul_le_mul_of_nonneg_left hbase (Real.exp_pos _).le
          _ = Real.exp (((d ^ 4 : ℕ) : ℝ) ^ 2 / ((n - d ^ 4 : ℕ) : ℝ)) *
                Real.exp (((d : ℝ) ^ 2 / 2) * q_of d - (m : ℝ) * δ_of d) *
                (1 + (d : ℝ) ^ 8 * (2 * (d : ℝ) ^ 7 / (2 : ℝ) ^ (d / 4)) ^ 3) := by
              have hexp : Real.exp (-(m : ℝ) * δ_of d) * Real.exp (((d : ℝ) ^ 2 / 2) * q_of d) =
                  Real.exp (((d : ℝ) ^ 2 / 2) * q_of d - (m : ℝ) * δ_of d) := by
                rw [← Real.exp_add]; congr 1; ring
              rw [show Real.exp (-(m : ℝ) * δ_of d) *
                (Real.exp (((d ^ 4 : ℕ) : ℝ) ^ 2 / ((n - d ^ 4 : ℕ) : ℝ)) *
                 Real.exp (((d : ℝ) ^ 2 / 2) * q_of d) *
                 (1 + (d : ℝ) ^ 8 * (2 * (d : ℝ) ^ 7 / (2 : ℝ) ^ (d / 4)) ^ 3)) =
                Real.exp (((d ^ 4 : ℕ) : ℝ) ^ 2 / ((n - d ^ 4 : ℕ) : ℝ)) *
                (Real.exp (-(m : ℝ) * δ_of d) * Real.exp (((d : ℝ) ^ 2 / 2) * q_of d)) *
                (1 + (d : ℝ) ^ 8 * (2 * (d : ℝ) ^ 7 / (2 : ℝ) ^ (d / 4)) ^ 3) by ring, hexp]
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcancel) (Real.exp_pos _).le)
                (by positivity)
      have htail_part : (1 / (n.factorial : ℝ)) *
            ∑ σ ∈ Ptail, gnmRatio N M m (overlapEdges d σ).card ≤ tailSum d := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) (by positivity)
        have hsm_card : (overlapEdges d σ).card ≤ m :=
          Finset.card_le_card (Finset.filter_subset _ _)
        have h1 := gnmRatio_le_inv_pow N M m (overlapEdges d σ).card hsm_card h2mM hmM hMN
        refine h1.trans (pow_le_pow_left₀ (by positivity) ?_ _)
        have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hMm_pos : (0 : ℝ) < ((M - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        have hplo_pos : 0 < p_lo := by linarith
        rw [div_le_div_iff₀ hMm_pos hplo_pos, one_mul]
        have := (le_div_iff₀ hNm_pos).mp hp1_ge
        linarith
      calc R_avg = (1 / (n.factorial : ℝ)) * ∑ σ ∈ Psmall, gnmRatio N M m (overlapEdges d σ).card +
            (1 / (n.factorial : ℝ)) * ∑ σ ∈ Ptail, gnmRatio N M m (overlapEdges d σ).card := by
            simp only [R_avg, hsplit_sum, mul_add]
        _ ≤ U d := add_le_add hsmall_part htail_part
    have hR_pos : 0 < R_avg := by
      have h1 : 0 < gnmRatio N M m (overlapEdges d 1).card := by
        simp only [gnmRatio]
        have hC1 : 0 < (N.choose M : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hMN)
        have hC2 : 0 < ((N - (2 * m - (overlapEdges d 1).card)).choose
            (M - (2 * m - (overlapEdges d 1).card)) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        have hC3 : 0 < ((N - m).choose (M - m) : ℝ) :=
          Nat.cast_pos.mpr (Nat.choose_pos (by omega))
        exact div_pos (mul_pos hC1 hC2) (sq_pos_of_pos hC3)
      have hsum_pos : 0 < ∑ σ : Equiv.Perm (QVert d), gnmRatio N M m (overlapEdges d σ).card :=
        Finset.sum_pos' (fun σ _ => by
          simp only [gnmRatio]
          exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _))
          ⟨1, Finset.mem_univ _, h1⟩
      exact mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos n))) hsum_pos
    have hinv_le : 1 / U d ≤ 1 / R_avg :=
      one_div_le_one_div_of_le hR_pos hR_le_U
    exact hinv_le.trans hsm
  · -- Eventually probGnm d (M_of d) (hypercube d ⊑ ·) ≤ 1
    filter_upwards [h_events] with d hEv
    simp only [probGnm]
    have hpos : (0 : ℝ) < ((gnmGraphs d (M_of d)).card : ℝ) := by
      rw [card_gnmGraphs]; exact Nat.cast_pos.mpr (Nat.choose_pos hEv.2.2.2.1)
    rw [div_le_one hpos]
    exact Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))

end MainGnmTheorem

end

end HypercubeRandom
