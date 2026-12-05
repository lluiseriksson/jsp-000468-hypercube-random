import HypercubeRandom.GnmToGnp

open Filter SimpleGraph
open scoped Topology

namespace Erdos578

/-!
# Erdős Problem #578 (JSP-000468): Hypercube `Q_d` in the Random Graph `G(2^d, p)`

Main formalization of Riordan (2000), *Spanning subgraphs of random graphs*, Combin. Probab.
Comput. 9 (2000), 125–148, resolving Erdős Problem #578 (`JSP-000468`):

- `erdos_578_riordan`: For every `p : unitInterval` with `(1 : ℝ) / 4 < p`,
  the probability that the binomial random graph `G(2^d, p)` contains a copy of the
  `d`-dimensional hypercube `Q_d` converges to `1` as `d → ∞`.
- `erdos_578`: Specialization to `p = 1 / 2`, matching `FormalConjectures/ErdosProblems/578.lean`
  verbatim.
-/

/-- **Riordan's Theorem (2000) for Hypercubes (`p > 1/4`)**:
For every fixed `p : unitInterval` with `(1 : ℝ) / 4 < p`, the probability that the
binomial random graph `G(Fin d → Bool, p)` contains a spanning copy of the `d`-dimensional
hypercube `Q_d` tends to `1` as `d → ∞`. -/
theorem erdos_578_riordan (p : unitInterval) (hp : (1 : ℝ) / 4 < p) :
    Tendsto
      (fun d : ℕ => binomialRandom (Fin d → Bool) p {G | (hypercube d).IsContained G})
      atTop (𝓝 1) :=
  HypercubeRandom.tendsto_binomialRandom_hypercube_one p hp

/-- **Erdős Problem #578 (`JSP-000468`, `p = 1/2`)**:
With probability tending to `1` as `d → ∞`, the random graph `G(2^d, 1/2)` contains a copy
of the `d`-dimensional hypercube `Q_d`. -/
theorem erdos_578 :
    Tendsto
      (fun d : ℕ =>
        binomialRandom (Fin d → Bool) ⟨1 / 2, by norm_num⟩ {G | (hypercube d).IsContained G})
      atTop (𝓝 1) :=
  erdos_578_riordan ⟨1 / 2, by norm_num⟩ (by norm_num)

end Erdos578
