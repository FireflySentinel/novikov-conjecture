# The Novikov conjecture for all groups

The [paper](paper/novikov.pdf) proves the homotopy invariance of higher signatures for every discrete group.

**Theorem 1.1.** Let $G$ be a discrete group, let $\psi\colon M'\to M$ be an orientation-preserving homotopy equivalence of closed oriented $d$-manifolds and let $f\colon M\to BG$ be continuous. For every integer $0\le i\le d/4$ and every $x\in H^{d-4i}(BG;\mathbb Q)$,

$$
\langle (f\circ \psi)^*x\smile L_i(M'),[M']\rangle
=\langle f^*x\smile L_i(M),[M]\rangle.
$$

The [Lean formalization](NovikovChallenge.lean) of the Novikov conjecture is complete. It proves Theorem 1.1, the Novikov conjecture in its original form for closed oriented smooth manifolds, together with Theorems 1.2, 1.3 and 1.4 of the paper; `lake comparator --config comparator.json` checks the proofs against the statements. A strengthening of Theorem 1.1 to topological manifolds is being added; it uses foundational theory of topological manifolds, such as Kirby–Siebenmann theory and topological transversality, that Mathlib does not yet provide, and will be finished by Wednesday.

For countable $G$, assembly over the family of finite subgroups followed by extension of scalars computes the rational projective $L$-theory of $\ell^1 G$. For torsion-free countable groups this gives

$$
L_j(\ell^1 G)\otimes\mathbb Q
\cong \bigoplus_{k\in\mathbb Z} H_{j-2k}(BG;\mathbb Q).
$$

The [LaTeX source](paper/novikov.tex) uses the [vector figure](paper/figures/path-orders.pdf), also available as an [editable Ipe file](paper/figures/path-orders.ipe). Running `latexmk -pdf novikov.tex` in `paper/` builds the paper.
