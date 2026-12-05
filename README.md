# JSP-000468 (Erdős Problem #578): Spanning Hypercube `Q_d` in the Random Graph `G(2^d, p)`

Complete, self-contained, clean-room **Lean 4.31.0** formalization of **Riordan's Theorem (2000)** resolving **Erdős Problem #578** (`JSP-000468`): for every fixed edge probability $p > 1/4$ (and in particular $p = 1/2$), the binomial random graph $G(2^d, p)$ contains a spanning copy of the $d$-dimensional hypercube $Q_d$ with probability tending to $1$ as $d \to \infty$.

## Main Theorems

Defined in [`HypercubeRandom/Main.lean`](HypercubeRandom/Main.lean) under namespace `Erdos578`, matching `FormalConjectures/ErdosProblems/578.lean` verbatim:

```lean
/-- Riordan (2000) for all p > 1/4. -/
theorem Erdos578.erdos_578_riordan (p : unitInterval) (hp : (1 : ℝ) / 4 < p) :
    Tendsto
      (fun d : ℕ => binomialRandom (Fin d → Bool) p {G | (hypercube d).IsContained G})
      atTop (𝓝 1)

/-- Erdős Problem #578 (JSP-000468, p = 1/2). -/
theorem Erdos578.erdos_578 :
    Tendsto
      (fun d : ℕ =>
        binomialRandom (Fin d → Bool) ⟨1 / 2, by norm_num⟩ {G | (hypercube d).IsContained G})
      atTop (𝓝 1)
```

## Proof Architecture

| Module | Contents |
|---|---|
| `HypercubeRandom/HypercubeIso.lean` | Verbatim `SimpleGraph.hypercube d`, bit-flip adjacency, $d$-regularity, $2|E(Q_d)| = d 2^d$, inductive proof of the Harper–Hart–Lindsey hypercube edge-isoperimetric inequality $2|E(Q_d[S])| \le |S|\log_2|S|$, and component-wise convexity of $x \mapsto x\log_2 x$. |
| `HypercubeRandom/ForestCount.lean` | Overlap subgraph $F(\pi)$ of two hypercube embeddings, list-detour closed-walk covering lemma (`exists_closed_walk_covering_comp`), component-wise isoperimetric bound (`card_edges_le_component_iso`), injective closed-walk encoding for fixed-subgraph preservation (`card_perms_containing_subgraph_le`), active vertex-set enumeration (`card_activeVerts_with_vc_le`), tail permutation counting (`card_perms_with_vc_le`), and canonical decomposition $F = M \sqcup R$ into isolated matching edges and components of size $\ge 3$. |
| `HypercubeRandom/GnmModel.lean` | Uniform fixed-edge-count model $G(2^d, M)$, exact Paley–Zygmund second-moment lower bound (`gnm_second_moment_bound`), exact falling-factorial correlation ratio `gnmRatio N M m s`, all-$s$ upper bound (`gnmRatio_le_inv_pow`), and exponential-cancellation bound (`gnmRatio_le_exp_mul_pow`). |
| `HypercubeRandom/SecondMomentGnm.lean` | Asymptotic evaluation of the second moment in $G(2^d, \lfloor p_0 \binom{2^d}{2}\rfloor)$ for every $p_0 \in (1/4, 1)$ split at active vertex count $v(\sigma) = d^4$: exact matching cancellation $\exp(\frac{d^2}{2} q - m\delta) \to 1$, non-matching decay $O(d^{29} 2^{-3\lfloor d/4\rfloor}) \to 0$, and tail decay $O(2^{-d}) \to 0$ via $\alpha = 1 - \frac{1}{2}\log_2(1/p_{\mathrm{lo}}) > 0$. |
| `HypercubeRandom/GnmToGnp.lean` | Exact disintegration of Mathlib's `SimpleGraph.binomialRandom (Fin d → Bool) p` into $G(2^d, M)$ layers, double-counting monotonicity of $M \mapsto \mathbb{P}_{G(2^d, M)}(Q_d \sqsubseteq G)$, exact algebraic mean/variance and Chebyshev lower-tail bound for $\mathrm{Bin}(N, p)$, and `ENNReal` convergence to $1$. |
| `HypercubeRandom/Main.lean` | Exported top-level theorems `Erdos578.erdos_578_riordan` and `Erdos578.erdos_578`. |
| `AxiomAudit.lean` | Standalone `#print axioms` audit script confirming strictly `[propext, Classical.choice, Quot.sound]`. |

## Verification & Reproduction

Requires Lean `v4.31.0` (pinned in `lean-toolchain`) and official `mathlib` `v4.31.0` (pinned in `lake-manifest.json`):

```bash
lake exe cache get
lake build
lake env lean AxiomAudit.lean
```

Expected `#print axioms` output:
```text
'Erdos578.erdos_578' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos578.erdos_578_riordan' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## References

- O. Riordan, *Spanning subgraphs of random graphs*, Combinatorics, Probability and Computing **9** (2000), 125–148.
- P. Erdős, Problem #578 (`JSP-000468`), [erdosproblems.com/578](https://www.erdosproblems.com/578).
- L. H. Harper, *Optimal assignments of numbers to vertices*, J. Soc. Indust. Appl. Math. **12** (1964), 131–135; S. Hart, *A note on the edges of the $n$-cube*, Discrete Math. **14** (1976), 157–163.

## Author & Attribution

- **Author:** Lluis Eriksson (`@lluiseriksson`), Independent Researcher, Östersund, Sweden (`editor@airr.science`).
- **AI Disclosure:** Formalized with transparent assistance from Google Antigravity AI; all proofs are 100% machine-checked by the Lean 4.31.0 kernel with zero `sorry`, `admit`, `native_decide`, or custom axioms.
- **License:** MIT License (see [`LICENSE`](LICENSE)).
