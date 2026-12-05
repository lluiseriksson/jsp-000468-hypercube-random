import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fintype.Pi

open scoped BigOperators Classical Finset
open Real Finset SimpleGraph

namespace SimpleGraph

/-- `hypercube d` is the `d`-dimensional hypercube graph `Q_d`: the vertices are
the `d`-bit vectors `Fin d → Bool`, and two vertices are adjacent iff they differ
in exactly one coordinate. Matches `FormalConjectures` verbatim. -/
def hypercube (d : ℕ) : SimpleGraph (Fin d → Bool) where
  Adj u v := #{i | u i ≠ v i} = 1
  symm.symm _ _ := by simp [eq_comm]
  loopless.irrefl _ := by simp

instance (d : ℕ) : DecidableRel (hypercube d).Adj :=
  fun u v => inferInstanceAs (Decidable (#{i | u i ≠ v i} = 1))

@[simp]
theorem hypercube_adj {d : ℕ} {u v : Fin d → Bool} :
    (hypercube d).Adj u v ↔ #{i | u i ≠ v i} = 1 := Iff.rfl

end SimpleGraph

namespace HypercubeRandom

/-!
# Hypercube Basic Properties and Edge-Isoperimetric Inequality

Proves:
1. Exact flip characterization of adjacency in `Q_d`, `d`-regularity, and
   `2 * |E(Q_d)| = d * 2^d`.
2. The hypercube edge-isoperimetric inequality (Harper / Hart / Lindsey):
   for every `S : Finset (Fin d → Bool)`,
   `2 * |E(Q_d[S])| ≤ |S| * log₂ |S|`.
3. Component-wise convexity bound: if `v₁, ..., v_c ≥ 2` sum to `v`, then
   `∑ v_i log₂ v_i ≤ (v - 2c + 2) log₂ (v - 2c + 2) + 2(c - 1)`.
-/

/-- Flip the `i`-th bit of a Boolean vector `u : Fin d → Bool`. -/
def flipBit {d : ℕ} (u : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  Function.update u i (!(u i))

lemma flipBit_involutive {d : ℕ} (u : Fin d → Bool) (i : Fin d) :
    flipBit (flipBit u i) i = u := by
  ext j
  unfold flipBit
  by_cases h : j = i
  · subst h; simp
  · simp [h]

lemma flipBit_injective {d : ℕ} (u : Fin d → Bool) :
    Function.Injective (flipBit u) := by
  intro i j hij
  by_contra hne
  have h1 := congrFun hij i
  unfold flipBit at h1
  simp [hne] at h1

lemma flipBit_ne_self {d : ℕ} (u : Fin d → Bool) (i : Fin d) :
    flipBit u i ≠ u := by
  intro h
  have h1 := congrFun h i
  unfold flipBit at h1
  simp at h1

lemma hypercube_adj_flipBit {d : ℕ} (u : Fin d → Bool) (i : Fin d) :
    (hypercube d).Adj u (flipBit u i) := by
  rw [hypercube_adj]
  have hset : (Finset.univ.filter fun j : Fin d => u j ≠ flipBit u i j) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, flipBit]
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  rw [hset, Finset.card_singleton]

/-- Adjacency in `Q_d` is equivalent to differing by a single bit flip. -/
lemma hypercube_adj_iff_flipBit {d : ℕ} {u v : Fin d → Bool} :
    (hypercube d).Adj u v ↔ ∃ i : Fin d, v = flipBit u i := by
  constructor
  · intro hadj
    rw [hypercube_adj, Finset.card_eq_one] at hadj
    rcases hadj with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    ext j
    unfold flipBit
    by_cases hji : j = i
    · subst hji
      have hmem : j ∈ Finset.univ.filter (fun k : Fin d => u k ≠ v k) := by
        rw [hi]; exact Finset.mem_singleton_self j
      rw [Finset.mem_filter] at hmem
      simp only [Function.update_self]
      cases hu : u j <;> cases hv : v j <;> simp_all
    · have hnot : j ∉ Finset.univ.filter (fun k : Fin d => u k ≠ v k) := by
        rw [hi]; simp [hji]
      rw [Finset.mem_filter] at hnot
      simp only [Function.update_of_ne hji]
      push Not at hnot
      exact (hnot (Finset.mem_univ j)).symm
  · rintro ⟨i, rfl⟩
    exact hypercube_adj_flipBit u i

/-- Every vertex of `Q_d` has degree `d`. -/
lemma hypercube_degree (d : ℕ) (u : Fin d → Bool) :
    (hypercube d).degree u = d := by
  have hnb : (hypercube d).neighborFinset u = Finset.univ.image (flipBit u) := by
    ext v
    simp only [mem_neighborFinset, hypercube_adj_iff_flipBit, Finset.mem_image,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
  rw [← card_neighborFinset_eq_degree, hnb, Finset.card_image_of_injective _ (flipBit_injective u),
    Finset.card_univ, Fintype.card_fin]

/-- Number of vertices of `Q_d` is `2^d`. -/
lemma card_hypercube_verts (d : ℕ) : Fintype.card (Fin d → Bool) = 2 ^ d := by
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Exact handshaking count: `2 * |E(Q_d)| = d * 2^d`. -/
lemma two_mul_hypercube_edgeFinset_card (d : ℕ) :
    2 * (hypercube d).edgeFinset.card = d * 2 ^ d := by
  have hhs := (hypercube d).sum_degrees_eq_twice_card_edges
  simp_rw [hypercube_degree] at hhs
  rw [Finset.sum_const, Finset.card_univ, card_hypercube_verts, smul_eq_mul, mul_comm] at hhs
  exact hhs.symm

lemma hypercube_edgeFinset_card {d : ℕ} (hd : 1 ≤ d) :
    (hypercube d).edgeFinset.card = d * 2 ^ (d - 1) := by
  have h2 := two_mul_hypercube_edgeFinset_card d
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    have : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
    conv_lhs => rw [this]
    rw [pow_succ, mul_comm]
  rw [hpow, mul_left_comm] at h2
  exact Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2) h2

section EntropyInequalities

/-- Key calculus step for the hypercube edge-isoperimetric inequality:
for `0 ≤ a ≤ b`, `a log₂ a + b log₂ b + 2 a ≤ (a + b) log₂ (a + b)`. -/
lemma entropy_isoperimetric_step {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a * Real.logb 2 a + b * Real.logb 2 b + 2 * a ≤ (a + b) * Real.logb 2 (a + b) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set t : ℝ := b / a
  have ht1 : 1 ≤ t := (one_le_div ha_pos).mpr hab
  -- Define f(x) = (1 + x) log(1 + x) - x log x - 2 log 2 on [1, ∞)
  let f : ℝ → ℝ := fun x => (1 + x) * Real.log (1 + x) - x * Real.log x - 2 * Real.log 2
  have hf_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f (Real.log (1 + x) - Real.log x) x := by
    intro x hx
    have hx_pos : 0 < x := Set.mem_Ioi.mp hx
    have h1x_pos : 0 < 1 + x := by linarith
    have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 x :=
      ((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + x)) x :=
      (h1.log h1x_pos.ne').congr_deriv (by ring)
    have h3 : HasDerivAt (fun s : ℝ => (1 + s) * Real.log (1 + s)) (Real.log (1 + x) + 1) x :=
      (h1.fun_mul h2).congr_deriv (by field_simp [h1x_pos.ne'])
    have h4 : HasDerivAt (fun s : ℝ => s * Real.log s) (Real.log x + 1) x :=
      ((hasDerivAt_id x).fun_mul (Real.hasDerivAt_log hx_pos.ne')).congr_deriv
        (by dsimp [id]; field_simp [hx_pos.ne'])
    exact ((h3.fun_sub h4).fun_sub (hasDerivAt_const x (2 * Real.log 2))).congr_deriv (by ring)
  have hmono : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) continuousOn_const
      · exact (continuousOn_const.add continuousOn_id).mul
          (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
            (fun x hx => by
              have hx1 : 1 ≤ x := Set.mem_Ici.mp hx
              show (1 + x) ≠ 0; linarith))
      · exact continuousOn_id.mul
          (Real.continuousOn_log.comp continuousOn_id
            (fun x hx => by
              have hx1 : 1 ≤ x := Set.mem_Ici.mp hx
              show x ≠ 0; linarith))
    · intro x hx
      rw [interior_Ici] at hx
      exact (hf_deriv x (by have : 1 < x := Set.mem_Ioi.mp hx; exact lt_trans zero_lt_one this)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx1 : 1 < x := Set.mem_Ioi.mp hx
      have hx0 : 0 < x := lt_trans zero_lt_one hx1
      rw [(hf_deriv x hx0).deriv]
      have hle : Real.log x ≤ Real.log (1 + x) := Real.log_le_log hx0 (by linarith)
      linarith
  have hf_ge0 : 0 ≤ f t := by
    have h0 := hmono Set.self_mem_Ici ht1 ht1
    have hf1 : f 1 = 0 := by
      dsimp only [f]
      norm_num
    linarith
  -- Scale f(t) ≥ 0 by a / log 2 > 0
  have hbt : b = a * t := by dsimp only [t]; field_simp [ha_pos.ne']
  have hab_eq : a + b = a * (1 + t) := by rw [hbt]; ring
  have hlog_b : Real.log b = Real.log a + Real.log t := by
    rw [hbt, Real.log_mul ha_pos.ne' (by linarith)]
  have hlog_ab : Real.log (a + b) = Real.log a + Real.log (1 + t) := by
    rw [hab_eq, Real.log_mul ha_pos.ne' (by linarith)]
  have hlin : a * Real.log a + b * Real.log b + 2 * a * Real.log 2 ≤ (a + b) * Real.log (a + b) := by
    have hdiff : (a + b) * Real.log (a + b) - (a * Real.log a + b * Real.log b + 2 * a * Real.log 2) =
        a * f t := by
      rw [hlog_b, hlog_ab, hbt]
      dsimp only [f]
      ring
    have hnn : 0 ≤ a * f t := mul_nonneg ha_pos.le hf_ge0
    linarith
  simp only [Real.logb]
  have hdiv := div_le_div_of_nonneg_right hlin hlog2.le
  have hrewL : (a * Real.log a + b * Real.log b + 2 * a * Real.log 2) / Real.log 2 =
      a * (Real.log a / Real.log 2) + b * (Real.log b / Real.log 2) + 2 * a := by
    field_simp [hlog2.ne']
  have hrewR : ((a + b) * Real.log (a + b)) / Real.log 2 =
      (a + b) * (Real.log (a + b) / Real.log 2) := by
    ring
  linarith

/-- Symmetric version of `entropy_isoperimetric_step` using `min a b`. -/
lemma entropy_isoperimetric_symm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * Real.logb 2 a + b * Real.logb 2 b + 2 * min a b ≤ (a + b) * Real.logb 2 (a + b) := by
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab]
    exact entropy_isoperimetric_step ha hab
  · rw [min_eq_right hba, add_comm a b]
    have := entropy_isoperimetric_step hb hba
    linarith

/-- Convexity step for component sizes `x, y ≥ 2`:
`x log₂ x + y log₂ y ≤ (x + y - 2) log₂ (x + y - 2) + 2`. -/
lemma mul_logb_add_le_merge {x y : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    x * Real.logb 2 x + y * Real.logb 2 y ≤
      (x + y - 2) * Real.logb 2 (x + y - 2) + 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let h : ℝ → ℝ := fun s => (s + y - 2) * Real.log (s + y - 2) - s * Real.log s -
      y * Real.log y + 2 * Real.log 2
  have hh_deriv : ∀ s ∈ Set.Ioi (1 : ℝ), HasDerivAt h (Real.log (s + y - 2) - Real.log s) s := by
    intro s hs
    have hs1 : 1 < s := Set.mem_Ioi.mp hs
    have hs0 : 0 < s := by linarith
    have hsy0 : 0 < s + y - 2 := by linarith
    have h1 : HasDerivAt (fun t : ℝ => t + y - 2) 1 s :=
      (((hasDerivAt_id s).fun_add (hasDerivAt_const s y)).fun_sub (hasDerivAt_const s 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => Real.log (t + y - 2)) (1 / (s + y - 2)) s :=
      (h1.log hsy0.ne').congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ => (t + y - 2) * Real.log (t + y - 2)) (Real.log (s + y - 2) + 1) s :=
      (h1.fun_mul h2).congr_deriv (by field_simp [hsy0.ne'])
    have h4 : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log s + 1) s :=
      ((hasDerivAt_id s).fun_mul (Real.hasDerivAt_log hs0.ne')).congr_deriv
        (by dsimp [id]; field_simp [hs0.ne'])
    exact (((h3.fun_sub h4).fun_sub (hasDerivAt_const s (y * Real.log y))).fun_add
      (hasDerivAt_const s (2 * Real.log 2))).congr_deriv (by ring)
  have hmono : MonotoneOn h (Set.Ici 2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 2)
    · refine ContinuousOn.add (ContinuousOn.sub (ContinuousOn.sub ?_ ?_) continuousOn_const) continuousOn_const
      · exact ((continuousOn_id.add continuousOn_const).sub continuousOn_const).mul
          (Real.continuousOn_log.comp ((continuousOn_id.add continuousOn_const).sub continuousOn_const)
            (fun s hs => by
              have hs2 : 2 ≤ s := Set.mem_Ici.mp hs
              show s + y - 2 ≠ 0; linarith))
      · exact continuousOn_id.mul
          (Real.continuousOn_log.comp continuousOn_id
            (fun s hs => by
              have hs2 : 2 ≤ s := Set.mem_Ici.mp hs
              show s ≠ 0; linarith))
    · intro s hs
      rw [interior_Ici] at hs
      have hs2 : 2 < s := Set.mem_Ioi.mp hs
      exact (hh_deriv s (Set.mem_Ioi.mpr (by linarith))).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hs2 : 2 < s := Set.mem_Ioi.mp hs
      rw [(hh_deriv s (Set.mem_Ioi.mpr (by linarith))).deriv]
      have hle : Real.log s ≤ Real.log (s + y - 2) := Real.log_le_log (by linarith) (by linarith)
      linarith
  have hh_ge0 : 0 ≤ h x := by
    have h0 := hmono Set.self_mem_Ici hx hx
    have hh2 : h 2 = 0 := by
      dsimp only [h]
      have : (2 : ℝ) + y - 2 = y := by ring
      rw [this]; ring
    linarith
  have hlin : x * Real.log x + y * Real.log y ≤
      (x + y - 2) * Real.log (x + y - 2) + 2 * Real.log 2 := by
    dsimp only [h] at hh_ge0; linarith
  simp only [Real.logb]
  have hdiv := div_le_div_of_nonneg_right hlin hlog2.le
  have hrewL : (x * Real.log x + y * Real.log y) / Real.log 2 =
      x * (Real.log x / Real.log 2) + y * (Real.log y / Real.log 2) := by ring
  have hrewR : ((x + y - 2) * Real.log (x + y - 2) + 2 * Real.log 2) / Real.log 2 =
      (x + y - 2) * (Real.log (x + y - 2) / Real.log 2) + 2 := by
    field_simp [hlog2.ne']
  linarith

/-- Component-wise convexity bound: if a nonempty `Finset ι` of size `c` has weights
`w : ι → ℕ` with `∀ i ∈ s, 2 ≤ w i` and `∑ i ∈ s, w i = v`, then
`∑ i ∈ s, (w i : ℝ) * log₂ (w i) ≤ (v - 2c + 2) * log₂ (v - 2c + 2) + 2 * (c - 1)`. -/
lemma sum_mul_logb_le_of_two_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (w : ι → ℕ) (hw : ∀ i ∈ s, 2 ≤ w i) :
    ∑ i ∈ s, (w i : ℝ) * Real.logb 2 (w i : ℝ) ≤
      (((∑ i ∈ s, w i) - 2 * s.card + 2 : ℕ) : ℝ) *
        Real.logb 2 (((∑ i ∈ s, w i) - 2 * s.card + 2 : ℕ) : ℝ) +
      2 * ((s.card - 1 : ℕ) : ℝ) := by
  induction s using Finset.cons_induction with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | cons a t ha ih =>
    by_cases ht : t.Nonempty
    · have hwa : 2 ≤ w a := hw a (Finset.mem_cons_self a t)
      have hwt : ∀ i ∈ t, 2 ≤ w i := fun i hi => hw i (Finset.mem_cons_of_mem hi)
      have hih := ih ht hwt
      have hsum_t_ge : 2 * t.card ≤ ∑ i ∈ t, w i := by
        calc 2 * t.card = ∑ _i ∈ t, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ t, w i := Finset.sum_le_sum hwt
      set V : ℕ := (∑ i ∈ t, w i) - 2 * t.card + 2
      have hV2 : 2 ≤ V := by omega
      have hcard_cons : (Finset.cons a t ha).card = t.card + 1 := Finset.card_cons ha
      have hsum_cons : ∑ i ∈ Finset.cons a t ha, w i = w a + ∑ i ∈ t, w i :=
        Finset.sum_cons ha
      have hmerge_nat : (∑ i ∈ Finset.cons a t ha, w i) - 2 * (Finset.cons a t ha).card + 2 =
          w a + V - 2 := by omega
      have hmerge_real : (((w a + V - 2 : ℕ) : ℝ)) = (w a : ℝ) + (V : ℝ) - 2 := by
        have : 2 ≤ w a + V := by omega
        rw [Nat.cast_sub this, Nat.cast_add]; norm_num
      have hmerge := mul_logb_add_le_merge (x := (w a : ℝ)) (y := (V : ℝ))
        (by exact_mod_cast hwa) (by exact_mod_cast hV2)
      rw [← hmerge_real] at hmerge
      have ht1 : 1 ≤ t.card := Finset.card_pos.mpr ht
      have hcard_sub : (((Finset.cons a t ha).card - 1 : ℕ) : ℝ) = ((t.card - 1 : ℕ) : ℝ) + 1 := by
        rw [hcard_cons]
        have : t.card + 1 - 1 = (t.card - 1) + 1 := by omega
        rw [this, Nat.cast_add, Nat.cast_one]
      rw [Finset.sum_cons ha, hmerge_nat, hcard_sub]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      have hwa : 2 ≤ w a := hw a (Finset.mem_cons_self a ∅)
      have hsub : w a - 2 + 2 = w a := Nat.sub_add_cancel hwa
      simp [hsub]

end EntropyInequalities

section HypercubeIsoperimetry

/-- Number of edges of `Q_d` with both endpoints inside `S`. -/
def inducedEdgeCount {d : ℕ} (S : Finset (Fin d → Bool)) : ℕ :=
  ((hypercube d).edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S).card

/-- Projection dropping the last coordinate of `Fin (d + 1) → Bool`. -/
def dropLast {d : ℕ} (u : Fin (d + 1) → Bool) : Fin d → Bool :=
  fun i => u i.castSucc

/-- Extending a `d`-bit vector with a final bit `b`. -/
def snocBit {d : ℕ} (u : Fin d → Bool) (b : Bool) : Fin (d + 1) → Bool :=
  Fin.snoc u b

lemma dropLast_snocBit {d : ℕ} (u : Fin d → Bool) (b : Bool) :
    dropLast (snocBit u b) = u := by
  ext i
  simp [dropLast, snocBit, Fin.snoc_castSucc]

lemma snocBit_dropLast {d : ℕ} (u : Fin (d + 1) → Bool) :
    snocBit (dropLast u) (u (Fin.last d)) = u := by
  ext i
  refine Fin.lastCases ?_ ?_ i
  · simp [snocBit]
  · intro j; simp [snocBit, dropLast, Fin.snoc_castSucc]

lemma snocBit_injective {d : ℕ} (b : Bool) : Function.Injective (fun u : Fin d → Bool => snocBit u b) := by
  intro u v h
  have := congrArg dropLast h
  simpa [dropLast_snocBit] using this

lemma hypercube_adj_snoc_same {d : ℕ} (u v : Fin d → Bool) (b : Bool) :
    (hypercube (d + 1)).Adj (snocBit u b) (snocBit v b) ↔ (hypercube d).Adj u v := by
  simp only [hypercube_adj]
  have hbij : (Finset.univ.filter fun i : Fin (d + 1) => snocBit u b i ≠ snocBit v b i) =
      (Finset.univ.filter fun j : Fin d => u j ≠ v j).image Fin.castSucc := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine Fin.lastCases ?_ ?_ i
    · simp [snocBit]
    · intro j
      simp only [snocBit, Fin.snoc_castSucc]
      constructor
      · intro h; exact ⟨j, h, rfl⟩
      · rintro ⟨k, hk, hkj⟩
        have : k = j := Fin.castSucc_injective d hkj
        rwa [← this]
  rw [hbij, Finset.card_image_of_injective _ (Fin.castSucc_injective d)]

lemma hypercube_adj_snoc_diff {d : ℕ} (u v : Fin d → Bool) {b₁ b₂ : Bool} (hb : b₁ ≠ b₂) :
    (hypercube (d + 1)).Adj (snocBit u b₁) (snocBit v b₂) ↔ u = v := by
  simp only [hypercube_adj]
  constructor
  · intro h1
    have hlast : Fin.last d ∈ Finset.univ.filter (fun i : Fin (d + 1) => snocBit u b₁ i ≠ snocBit v b₂ i) := by
      simp [snocBit, hb]
    have hsing : Finset.univ.filter (fun i : Fin (d + 1) => snocBit u b₁ i ≠ snocBit v b₂ i) = {Fin.last d} := by
      exact Finset.card_eq_one.mp h1 |>.elim fun x hx => by
        rw [hx] at hlast
        rw [Finset.mem_singleton] at hlast
        rw [hlast]; exact hx
    ext j
    have hnot : j.castSucc ∉ Finset.univ.filter (fun i : Fin (d + 1) => snocBit u b₁ i ≠ snocBit v b₂ i) := by
      rw [hsing, Finset.mem_singleton]
      exact Fin.castSucc_ne_last j
    rw [Finset.mem_filter] at hnot
    push Not at hnot
    have := hnot (Finset.mem_univ _)
    simpa [snocBit] using this
  · rintro rfl
    have hset : Finset.univ.filter (fun i : Fin (d + 1) => snocBit u b₁ i ≠ snocBit u b₂ i) = {Fin.last d} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine Fin.lastCases ?_ ?_ i
      · simp [snocBit, hb]
      · intro j
        simp [snocBit, Fin.castSucc_ne_last]
    rw [hset, Finset.card_singleton]

/-- **Hypercube Edge-Isoperimetric Inequality (Harper / Hart / Lindsey)**:
for every `d : ℕ` and every vertex subset `S ⊆ {0, 1}^d`,
`2 * |E(Q_d[S])| ≤ |S| * log₂ |S|`. -/
theorem hypercube_edge_isoperimetric (d : ℕ) (S : Finset (Fin d → Bool)) :
    2 * (inducedEdgeCount S : ℝ) ≤ (S.card : ℝ) * Real.logb 2 (S.card : ℝ) := by
  induction d with
  | zero =>
    have hempty : ((hypercube 0).edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rw [Finset.mem_filter, mem_edgeFinset] at he
      rcases e with ⟨u, v⟩
      have hadj : (hypercube 0).Adj u v := he.1
      rw [hypercube_adj] at hadj
      simp at hadj
    unfold inducedEdgeCount
    rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]
    have hcard : S.card ≤ 1 := by
      calc S.card ≤ Fintype.card (Fin 0 → Bool) := Finset.card_le_univ S
        _ = 1 := by simp
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h | h <;> simp [h]
  | succ d ih =>
    -- Split S into S0 (last bit false) and S1 (last bit true)
    let S0 : Finset (Fin d → Bool) := Finset.univ.filter fun u => snocBit u false ∈ S
    let S1 : Finset (Fin d → Bool) := Finset.univ.filter fun u => snocBit u true ∈ S
    have hcard_split : S.card = S0.card + S1.card := by
      have hdisj : Disjoint (S0.image fun u => snocBit u false) (S1.image fun u => snocBit u true) := by
        rw [Finset.disjoint_left]
        intro x hx0 hx1
        rcases Finset.mem_image.mp hx0 with ⟨u, _, rfl⟩
        rcases Finset.mem_image.mp hx1 with ⟨v, _, hv⟩
        have hlast := congrFun hv (Fin.last d)
        simp [snocBit] at hlast
      have hunion : S = (S0.image fun u => snocBit u false) ∪ (S1.image fun u => snocBit u true) := by
        ext x
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          S0, S1]
        constructor
        · intro hx
          cases hb : x (Fin.last d)
          · left; refine ⟨dropLast x, ?_, ?_⟩
            · rw [← hb, snocBit_dropLast]; exact hx
            · rw [← hb, snocBit_dropLast]
          · right; refine ⟨dropLast x, ?_, ?_⟩
            · rw [← hb, snocBit_dropLast]; exact hx
            · rw [← hb, snocBit_dropLast]
        · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> exact hu
      rw [hunion, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (snocBit_injective false),
        Finset.card_image_of_injective _ (snocBit_injective true)]
    -- Partition edges of Q_{d+1}[S] into: inside false-layer, inside true-layer, and crossing
    let Eall := (hypercube (d + 1)).edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S
    let E0 := ((hypercube d).edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S0).image
      (Sym2.map fun u => snocBit u false)
    let E1 := ((hypercube d).edgeFinset.filter fun e => ∀ v ∈ e, v ∈ S1).image
      (Sym2.map fun u => snocBit u true)
    let Ecross := (S0 ∩ S1).image fun u => s(snocBit u false, snocBit u true)
    have hE_sub : Eall ⊆ E0 ∪ (E1 ∪ Ecross) := by
      intro e he
      rw [Finset.mem_filter, mem_edgeFinset] at he
      rcases e with ⟨x, y⟩
      have hadj : (hypercube (d + 1)).Adj x y := he.1
      have hxS : x ∈ S := he.2 x (Sym2.mem_mk_left x y)
      have hyS : y ∈ S := he.2 y (Sym2.mem_mk_right x y)
      have hx_eq := snocBit_dropLast x
      have hy_eq := snocBit_dropLast y
      cases hbx : x (Fin.last d) <;> cases hby : y (Fin.last d)
      · -- Both false
        apply Finset.mem_union_left
        rw [Finset.mem_image]
        refine ⟨s(dropLast x, dropLast y), ?_, ?_⟩
        · rw [Finset.mem_filter, mem_edgeFinset]
          refine ⟨?_, ?_⟩
          · rw [mem_edgeSet, ← hypercube_adj_snoc_same _ _ false]
            have hx' : snocBit (dropLast x) false = x := by rw [← hbx]; exact hx_eq
            have hy' : snocBit (dropLast y) false = y := by rw [← hby]; exact hy_eq
            rw [hx', hy']; exact hadj
          · intro v hv
            rcases Sym2.mem_iff.mp hv with rfl | rfl
            · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; rw [← hbx, hx_eq]; exact hxS
            · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; rw [← hby, hy_eq]; exact hyS
        · simp only [Sym2.map_mk]
          have hx' : snocBit (dropLast x) false = x := by rw [← hbx]; exact hx_eq
          have hy' : snocBit (dropLast y) false = y := by rw [← hby]; exact hy_eq
          rw [hx', hy']
      · -- x false, y true: crossing
        apply Finset.mem_union_right
        apply Finset.mem_union_right
        rw [Finset.mem_image]
        have hux_eq : dropLast x = dropLast y := by
          rw [← hx_eq, ← hy_eq, hbx, hby] at hadj
          exact (hypercube_adj_snoc_diff _ _ Bool.false_ne_true).mp hadj
        refine ⟨dropLast x, ?_, ?_⟩
        · rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, ?_⟩, ⟨Finset.mem_univ _, ?_⟩⟩
          · rw [← hbx, hx_eq]; exact hxS
          · rw [hux_eq, ← hby, hy_eq]; exact hyS
        · rw [← hbx, hx_eq, hux_eq, ← hby, hy_eq]
      · -- x true, y false: crossing
        apply Finset.mem_union_right
        apply Finset.mem_union_right
        rw [Finset.mem_image]
        have hux_eq : dropLast x = dropLast y := by
          rw [← hx_eq, ← hy_eq, hbx, hby] at hadj
          exact (hypercube_adj_snoc_diff _ _ Bool.false_ne_true.symm).mp hadj
        refine ⟨dropLast y, ?_, ?_⟩
        · rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter]
          refine ⟨⟨Finset.mem_univ _, ?_⟩, ⟨Finset.mem_univ _, ?_⟩⟩
          · rw [← hby, hy_eq]; exact hyS
          · rw [← hux_eq, ← hbx, hx_eq]; exact hxS
        · rw [← hby, hy_eq, ← hux_eq, ← hbx, hx_eq, Sym2.eq_swap]
      · -- Both true
        apply Finset.mem_union_right
        apply Finset.mem_union_left
        rw [Finset.mem_image]
        refine ⟨s(dropLast x, dropLast y), ?_, ?_⟩
        · rw [Finset.mem_filter, mem_edgeFinset]
          refine ⟨?_, ?_⟩
          · rw [mem_edgeSet, ← hypercube_adj_snoc_same _ _ true]
            have hx' : snocBit (dropLast x) true = x := by rw [← hbx]; exact hx_eq
            have hy' : snocBit (dropLast y) true = y := by rw [← hby]; exact hy_eq
            rw [hx', hy']; exact hadj
          · intro v hv
            rcases Sym2.mem_iff.mp hv with rfl | rfl
            · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; rw [← hbx, hx_eq]; exact hxS
            · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; rw [← hby, hy_eq]; exact hyS
        · simp only [Sym2.map_mk]
          have hx' : snocBit (dropLast x) true = x := by rw [← hbx]; exact hx_eq
          have hy' : snocBit (dropLast y) true = y := by rw [← hby]; exact hy_eq
          rw [hx', hy']
    have hcard_E : inducedEdgeCount S ≤ inducedEdgeCount S0 + inducedEdgeCount S1 + min S0.card S1.card := by
      have h1 : Eall.card ≤ E0.card + (E1.card + Ecross.card) := by
        calc Eall.card ≤ (E0 ∪ (E1 ∪ Ecross)).card := Finset.card_le_card hE_sub
          _ ≤ E0.card + (E1 ∪ Ecross).card := Finset.card_union_le _ _
          _ ≤ E0.card + (E1.card + Ecross.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      have hE0 : E0.card ≤ inducedEdgeCount S0 := Finset.card_image_le
      have hE1 : E1.card ≤ inducedEdgeCount S1 := Finset.card_image_le
      have hEc : Ecross.card ≤ min S0.card S1.card := by
        calc Ecross.card ≤ (S0 ∩ S1).card := Finset.card_image_le
          _ ≤ min S0.card S1.card :=
            le_min (Finset.card_le_card Finset.inter_subset_left)
              (Finset.card_le_card Finset.inter_subset_right)
      change Eall.card ≤ inducedEdgeCount S0 + inducedEdgeCount S1 + min S0.card S1.card
      omega
    have hcard_real : (inducedEdgeCount S : ℝ) ≤
        (inducedEdgeCount S0 : ℝ) + (inducedEdgeCount S1 : ℝ) + min (S0.card : ℝ) (S1.card : ℝ) := by
      have : ((min S0.card S1.card : ℕ) : ℝ) = min (S0.card : ℝ) (S1.card : ℝ) := Nat.cast_min _ _
      rw [← this]
      exact_mod_cast hcard_E
    have hih0 := ih S0
    have hih1 := ih S1
    have hent := entropy_isoperimetric_symm (a := (S0.card : ℝ)) (b := (S1.card : ℝ))
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hS_cast : (S.card : ℝ) = (S0.card : ℝ) + (S1.card : ℝ) := by exact_mod_cast hcard_split
    rw [hS_cast]
    linarith

end HypercubeIsoperimetry

end HypercubeRandom
