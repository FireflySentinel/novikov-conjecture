# The Novikov conjecture for all groups

[![Lean](https://github.com/FireflySentinel/novikov-conjecture/actions/workflows/lean.yml/badge.svg)](https://github.com/FireflySentinel/novikov-conjecture/actions/workflows/lean.yml)

The [paper](paper/novikov.pdf) proves the homotopy invariance of higher signatures for every discrete group.

**Theorem 1.1.** Let $G$ be a discrete group, let $\psi\colon M'\to M$ be an orientation-preserving homotopy equivalence of closed oriented $d$-manifolds and let $f\colon M\to BG$ be continuous. For every integer $0\le i\le d/4$ and every $x\in H^{d-4i}(BG;\mathbb Q)$,

$$
\langle (f\circ \psi)^*x\smile L_i(M'),[M']\rangle
=\langle f^*x\smile L_i(M),[M]\rangle.
$$

For countable $G$, assembly over the family of finite subgroups followed by extension of scalars computes the rational projective $L$-theory of $\ell^1 G$. For torsion-free countable groups this gives

$$
L_j(\ell^1 G)\otimes\mathbb Q
\cong \bigoplus_{k\in\mathbb Z} H_{j-2k}(BG;\mathbb Q).
$$

## Lean formalization

The Lean formalization of the Novikov conjecture is complete. The [Comparator configuration](comparator.json) lists Theorems 1.1 to 1.4 of the paper. The [challenge](NovikovChallenge.lean) imports only the [definitions](NovikovDefinitions/) and their Mathlib dependencies. The [proofs](Novikov.lean) use the same definitions. Each theorem number below links to its statement, and each Lean name links to its proof in the `Novikov` namespace.

| Theorem | Result | Lean declaration |
| --- | --- | --- |
| [1.1](NovikovChallenge/Novikov.lean#L11) | The Novikov conjecture for closed oriented smooth manifolds | [`novikov`](Novikov/NovikovTheorem.lean#L90) |
| [1.2](NovikovChallenge/Assembly.lean#L9) | Rational projective $L$-theory of $\ell^1 G$ via assembly over finite subgroups | [`assembly`](Novikov/AssemblyFinal.lean#L39) |
| [1.3](NovikovChallenge/Vanishing.lean#L12) | Vanishing of $\mathbf L_{\mathbb Q}(\ell^1(G,A))$ from its vanishing for all finite subgroups | [`vanishing`](Novikov/VanishingParity.lean#L105) |
| [1.4](NovikovChallenge/HermitianTransfer.lean#L14) | Hermitian transfer | [`hermitianTransfer`](Novikov/HermitianTransfer.lean#L20) |

Theorem 1.1 is the Novikov conjecture in its original form, for closed oriented smooth manifolds. A strengthening of Theorem 1.1 to topological manifolds is being added; it uses foundational theory of topological manifolds, such as Kirby–Siebenmann theory and topological transversality, that Mathlib does not yet provide, and will be finished by Wednesday.

## Building and comparing the proofs

On Linux x86-64, install elan and Bubblewrap. From the repository root, run

```sh
lake exe mathlib/cache get
lake build Novikov NovikovChallenge
ulimit -s unlimited
lake comparator --config comparator.json
```

The 4 `sorry` warnings come from the statements in `NovikovChallenge/`. CI rejects `sorry` and `admit` in the proof library.

The [vendored modules](OAI/) are adapted from [OpenAI's math repository](https://github.com/openai/math/tree/main/lean/OAI) under the Apache License 2.0, as recorded in the [notice](OAI/NOTICE).

The [LaTeX source](paper/novikov.tex) uses the [vector figure](paper/figures/path-orders.pdf), also available as an [editable Ipe file](paper/figures/path-orders.ipe). Running `latexmk -pdf novikov.tex` in `paper/` builds the paper.
