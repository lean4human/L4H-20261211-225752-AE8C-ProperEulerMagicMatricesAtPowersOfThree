# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Proper Euler magic matrices at powers of three starting at nine

## Original statement

    For every integer $k\ge 2$, set $n=3^k$. Does there exist a matrix $M\in\mathbb Z^{n\times n}$ and a nonzero integer $\gamma$ such that
    
    $$
    MM^{\mathsf T}=\gamma I_n,\qquad
    \sum_{i=0}^{n-1}M_{i,i}^{2}=\gamma,\qquad
    \sum_{i=0}^{n-1}M_{i,n-1-i}^{2}=\gamma,
    $$
    
    and the entry squares $M_{i,j}^{2}$ are pairwise distinct over all $n^2$ positions?

## Source or original work

    Sanjit Singh Mehat, Tensor constructions for Euler magic matrices and proper examples of orders 9, 27, 81 and 243 (2026). Section Nine, Problem Nine dot One, page fourteen.

## Definitions and assumptions

    Both row and column indices run from $0$ through $n-1$. The matrix and its constant may depend on $k$.
