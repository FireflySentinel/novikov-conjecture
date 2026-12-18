# The Novikov conjecture and the $L$-theory of $\ell^1$ crossed products

The [paper](paper/novikov.pdf) proves the homotopy invariance of higher signatures for every discrete group.

**Theorem 1.1.** Let $h\colon M'\to M$ be an orientation-preserving homotopy equivalence of closed oriented $n$-manifolds and let $f\colon M\to BG$ be a continuous map to the classifying space of a discrete group $G$. For every integer $0\le i\le n/4$ and every $x\in H^{n-4i}(BG;\mathbb Q)$,

$$
\langle (f\circ h)^*x\smile L_i(M'),[M']\rangle
=\langle f^*x\smile L_i(M),[M]\rangle.
$$

The proof computes the rational projective $L$-theory of $\ell^1 G$ by assembly from the finite subgroups of $G$ when $G$ is countable. For torsion-free countable groups this gives

$$
L_j(\ell^1 G)\otimes\mathbb Q
\cong \bigoplus_{k\in\mathbb Z} H_{j-2k}(BG;\mathbb Q).
$$

The [LaTeX source](paper/novikov.tex) is self-contained. To build the paper, run `latexmk -pdf novikov.tex` in `paper/`.
