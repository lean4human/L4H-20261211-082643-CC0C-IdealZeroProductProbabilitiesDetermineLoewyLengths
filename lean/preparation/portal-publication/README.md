# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Recovering Loewy lengths from ideal zero-product probabilities

## Original statement

    For every pair of rings and decompositions described in the assumptions, suppose that
    $$
    \zeta_k(R)=\zeta_k(S)\qquad\text{for every integer }k\ge 2.
    $$
    The conjecture asserts that $m=\ell$ and that there is a bijection
    $$
    \sigma:\{1,\ldots,m\}\longrightarrow\{1,\ldots,\ell\}
    $$
    such that $L(R_i)=L(S_{\sigma(i)})$ for every $i\in\{1,\ldots,m\}$. In particular, the multisets of Loewy lengths agree, including multiplicities.

## Source or original work

    Sukrit Chakraborty and Sourav Kanti Patra, Ideal Zero-Product Probability in Finite Commutative Rings, arXiv version one, 2026. Section Four, subsection Three, Conjecture Four dot Eleven, page thirteen.

## Definitions and assumptions

    Let $R$ and $S$ be finite commutative rings with identity in which every ideal is principal. Fix ring isomorphisms
    $$
    R \cong \prod_{i=1}^{m} R_i,\qquad S \cong \prod_{j=1}^{\ell} S_j,
    $$
    where each $R_i$ and $S_j$ is a finite chain ring, meaning its ideals are linearly ordered by inclusion. For a finite chain ring $A$ with unique maximal ideal $M_A$, write $L(A)$ for the least positive integer $n$ with $M_A^n=(0)$.
    
    For a finite commutative ring $A$, let $\mathcal I(A)$ be the set of all ideals of $A$. For each integer $k\ge 2$, define
    $$
    \zeta_k(A)=
    \frac{\left|\left\{(I_1,\ldots,I_k)\in\mathcal I(A)^k : I_1\cdots I_k=(0)\right\}\right|}
         {|\mathcal I(A)|^k}.
    $$
    The tuples are ordered, repetitions are allowed, and the sample includes both the zero and unit ideals.
