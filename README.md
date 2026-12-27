# Erdős's Lower Bound for Lebesgue Constants of Lagrange Interpolation (Erdős Problem 1129)

**Formalized in Lean 4 by Gemini Neon.**

- **Author / Maintainer**: 洪浩淼 (Hong Haomiao) (`@dumbjack`, `281856524+dumbjack@users.noreply.github.com`)
- **Formalization**: Gemini Neon
- **Source Statement**: [`FormalConjectures/ErdosProblems/1129.lean`](https://github.com/google-deepmind/formal-conjectures) (`Erdos1129.erdos_1129.variants.erdos_lower_bound`) in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures)
- **Original Reference**: Paul Erdős, *Problems and results on the theory of interpolation. II*, Acta Mathematica Academiae Scientiarum Hungaricae **12** (1961), 235–244; Erdős Problem #1129.

## Theorem Statement

There exists an absolute constant $C \in \mathbb{R}$ such that for all $n \ge 1$ and all node sets $-1 \le x_1 < \cdots < x_n \le 1$, the Lebesgue constant $\Lambda(x) = \max_{t \in [-1, 1]} \sum_{k=1}^n |l_k(t)|$ satisfies
$$\Lambda(x) > \frac{2}{\pi} \log n - C.$$

```lean
theorem erdos_1129.variants.erdos_lower_bound :
    ∃ C : ℝ, ∀ (n : ℕ) (x : Fin n → ℝ), 1 ≤ n → IsNodeSet x →
      2 / Real.pi * Real.log n - C < lebesgueConstant x
```

## Proof Outline (`Solution.lean`)

The formalization follows Erdős's 1961 proof in six self-contained sections (4,527 lines):

1. **Lebesgue Function, Symmetry & Nodal Polynomials**: Continuity of `lebesgueFunction`, `1 ≤ lebesgueConstant x`, reflection symmetry `negRevNodes` (`x_i ↦ -x_{n-1-i}`), and Lagrange interpolation via `nodalPoly x`.
2. **Trigonometric Polynomials, M. Riesz's Lemma & Bernstein–Markov Inequalities**: Zero-spacing lemma for real trigonometric polynomials (Lemma 5), Bernstein's derivative inequality, Markov–Bernstein inequality on `[-1, 1]`, and Fejér-kernel localized polynomials (Lemma 4).
3. **Erdős Lemma 1 (Pointwise Basis Lower Bound)**: At the maximizer $x_0 = \cos\theta_0$ of $|\omega(z)|$ on $[-1, 1]$, every node $x_k = \cos\theta_k$ satisfies $|l_k(x_0)| \ge \max(\sin\theta_k, \tfrac{1}{2n}) / (n|x_0 - x_k|)$.
4. **Erdős Lemmas 2 & 3 (Angular Summation & Local Cluster Bound)**: Unified Abel-summation lower bound for well-distributed angular intervals on both sides of $\theta_0$ (Lemma 2), and the uniform lower bound $1/(4\pi^2 t^2)$ for nodes within $|\theta_k - \theta_0| \le t\pi/n$ (Lemma 3).
5. **Erdős Lemma 6 (Sparse-Interval Amplification)**: Blended polynomial combining interior nodes with Chebyshev zeros outside $[a_0, b_0]$, boosted by high powers of a Fejér polynomial $F^p$ and a dyadic shell decay estimate to find $\alpha_0 \in [a_0 + \Delta/2, b_0 - \Delta/2]$ and an exterior node $i$ with $|l_i(\cos\alpha_0)| > t$.
6. **Basis Transfer & Three-Case Final Assembly**: Trigonometric transfer from $\cos\alpha_0$ back to $x_0$ yielding $|l_i(x_0)| > 62\log t$, followed by the three-case split on maximal cluster scale $j_{\max}$ and maximal sparsity scale $t_{\max}$ above $C_0 = 3^{60}$.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Build**: `lake build Challenge Solution` — 0 errors, 0 warnings, 0 `sorry` in `Solution.lean` (~38s)
- **Axioms**: `#print axioms Erdos1129.erdos_1129.variants.erdos_lower_bound` depends strictly on `[propext, Classical.choice, Quot.sound]`
- **Signature Parity**: `set_option pp.all true` diff between `Challenge` and `Solution` on `IsNodeSet`, `lebesgueFunction`, `lebesgueConstant`, and `@Erdos1129.erdos_1129.variants.erdos_lower_bound` is 0 bytes.

## License

Apache-2.0
