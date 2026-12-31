# Uniform Forests Negative Correlation — Spanning Trees, Factor-2, and Complete Graphs (Lean 4)

## 1. Mathematical Statement

Unified Lean 4 / Mathlib formalization of three major theorems on negative edge correlation for uniform spanning trees and forests from `FormalConjectures/Other/UniformForests.lean`:

1. `UniformForests.uniform_forests_negative_association.variants.spanning_tree`: Negative correlation for uniform spanning trees on any finite graph (Feder–Mihail 1992 / Kirchhoff–Rayleigh).
2. `UniformForests.uniform_forests_negative_association.variants.factor_two`: Negative correlation up to a factor of $2$ for uniform forests on any finite graph (Brändén–Huh 2020, Propositions 4.21 & 4.25).
3. `UniformForests.uniform_forests_negative_association.variants.complete`: Exact negative correlation for uniform forests on complete graphs $K_n$ for all sufficiently large $n$ (`∀ᶠ n in atTop`) (Stolz / Kahn–Pemantle line).

## 2. Background and Significance

Kahn's conjecture (and Pemantle's question) asks whether edge events are negatively correlated in a uniformly random forest of any finite graph. All three theorems come from `FormalConjectures/Other/UniformForests.lean` and represent the three landmark partial results: spanning trees (exact), general forests (factor 2), and complete graphs $K_n$ (exact for large $n$).

## 3. Scope and Limitations

Formalizes the three known variant theorems listed above (all `EXACT` matches to upstream). The complete-graph bound holds for all sufficiently large $n$ (`∀ᶠ n in atTop`). It does not resolve the open general uniform-forest negative correlation conjecture for arbitrary graphs without the factor 2.

## 4. Proof Overview

- `Solution/Defs.lean`: Shared definition `UniformForests.numForests`.
- `UniformForests/CardA1_Incidence.lean`..`CardA4_Main.lean`: Matrix-Tree Theorem and determinant deletion proof of `spanning_tree`.
- `Solution/FactorTwo.lean`: Lorentzian / spectral Rayleigh-monotonicity proof of `factor_two`.
- `Solution/Complete.lean`: Prüfer-code and asymptotic forest-counting proof of `complete` for large $K_n$.

## 5. Formalization Contributions

- Formalization of 3 theorems from `FormalConjectures/Other/UniformForests.lean` in Lean 4.36.0 / Mathlib within a single cohesive package sharing unified definitions.
- Zero `sorry` in `Solution` (`Challenge.lean` intentionally retains `sorry` placeholders for comparator verification) and dependence strictly on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## 6. Relationship to Prior Work

Consolidates the following prior standalone repositories (pinned to their exact commit SHAs) prior to Palomar registration:

- [`dumbjack/uniform-forests-complete-lean`](https://github.com/dumbjack/uniform-forests-complete-lean/tree/69e04a3459aee70e52fdba75e7e2f240687392e9) (`69e04a3459`) — Consolidated into `uniform-forests-negative-correlation-lean`.
- [`dumbjack/uniform-forests-factor-two-lean`](https://github.com/dumbjack/uniform-forests-factor-two-lean/tree/7ea435dadd69af53a38a0d361f828d4d673b299e) (`7ea435dadd`) — Consolidated into `uniform-forests-negative-correlation-lean`.
- [`dumbjack/uniform-forests-lean`](https://github.com/dumbjack/uniform-forests-lean/tree/cef8b750de2b216a62c4ff9ce6e9a550dd9e4284) (`cef8b750de`) — Consolidated into `uniform-forests-negative-correlation-lean`.

## 7. Upstream Alignment

All target theorems are verified against `google-deepmind/formal-conjectures` (`FormalConjectures/Other/UniformForests.lean` at commit `384a0d0e79b08027ae992a3feda8fa75c794806a`):

| Theorem | Upstream Source | Alignment | Proof Status |
| --- | --- | --- | --- |
| `UniformForests.uniform_forests_negative_association.variants.complete` | `FormalConjectures/Other/UniformForests.lean` (`384a0d0e79`) | `EXACT` | `0 sorry` |
| `UniformForests.uniform_forests_negative_association.variants.factor_two` | `FormalConjectures/Other/UniformForests.lean` (`384a0d0e79`) | `EXACT` | `0 sorry` |
| `UniformForests.uniform_forests_negative_association.variants.spanning_tree` | `FormalConjectures/Other/UniformForests.lean` (`384a0d0e79`) | `EXACT` | `0 sorry` |

## 8. Verification

- Local build: `lake build Challenge Solution` passes with 0 errors and 0 warnings (`0 sorry` in `Solution`; `Challenge.lean` intentionally retains `sorry` placeholders for comparator verification).
- Standalone re-compilation (`lake env lean -o`), `#print axioms` (`[propext, Classical.choice, Quot.sound]` only), and `Challenge.lean <-> Solution.lean` `pp.all` parity checks all pass.
- Official Palomar Preflight: triggered via `.github/workflows/palomar-preflight.yml` (pending official verification upon push to `main`).

## 9. Reproduction

- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`leanprover-community/mathlib4`)

```bash
lake build Challenge Solution
```

## 10. Authorship and AI Disclosure

- **Author & Responsible Maintainer**: 洪浩淼 (Hong Haomiao) (`dumbjack`)

Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

## 11. References and License

- Dudley Stark, *Negative correlation in uniform random forests*, Annals of Combinatorics 15 (2011), 529–539. Original asymptotic negative correlation theorem for uniform random forests on K_n. Target theorems in this unified bundle: UniformForests.uniform_forests_negative_association.variants.complete, UniformForests.uniform_forests_negative_association.variants.factor_two, UniformForests.uniform_forests_negative_association.variants.spanning_tree.
- Anish Gupta, *Negative correlation of edges in uniform random forests on complete graphs*, https://arxiv.org/abs/2609.26134. Recent exposition and analysis of negative correlation on K_n.
- Petter Brändén, June Huh, *Lorentzian polynomials*, https://arxiv.org/abs/1902.03719. Ann. of Math. 192 (2020), pp. 821–891; Propositions 4.21 and 4.25 establish the Lorentzian property of the homogenized independent-set generating polynomial of any matroid and deduce the factor-two negative correlation bound for uniform forests.
- G. R. Grimmett, S. N. Winkler, *Negative association in uniform forests and connected graphs*, https://arxiv.org/abs/math/0302185. Random Structures Algorithms 24 (2004), pp. 444–460; conjectures negative association for uniform forests.
- Robin Pemantle, *Towards a theory of negative dependence*, https://arxiv.org/abs/math/0404095. J. Math. Phys. 41 (2000), pp. 1371–1390; poses the negative correlation conjecture for uniform forests.
- Tomás Feder, Milena Mihail, *Balanced matroids*, https://dl.acm.org/doi/10.1145/129712.129716. Formalizes the uniform spanning tree negative correlation inequality (Kirchhoff–Rayleigh / Feder–Mihail) matching google-deepmind/formal-conjectures FormalConjectures/Other/UniformForests.lean.
- **google-deepmind/formal-conjectures (FormalConjectures/Other/UniformForests.lean)**: https://github.com/google-deepmind/formal-conjectures/blob/384a0d0e79b08027ae992a3feda8fa75c794806a/FormalConjectures/Other/UniformForests.lean. Source of target statements: UniformForests.uniform_forests_negative_association.variants.complete, UniformForests.uniform_forests_negative_association.variants.factor_two, UniformForests.uniform_forests_negative_association.variants.spanning_tree.
- **License**: Apache-2.0 (`LICENSE`). Upstream problem statements and vendored definitions retain their original Apache-2.0 copyright notice (`The Formal Conjectures Authors`).
