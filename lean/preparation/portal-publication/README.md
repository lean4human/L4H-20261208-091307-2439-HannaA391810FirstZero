# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hanna’s first zero in each Laurent row of OEIS A391810, Comment (C.11)

## Original statement

    For every integer $n\ge 5$, let $q=\operatorname{prime}(\pi(n)+1)$ be the least prime strictly greater than $n$. Is $q$ the first zero in row $n$ of A391810? Equivalently, do the following conditions hold for every such $n$?
    
    $$q\le B_n,\qquad T(n,q)=0,\qquad T(n,k)\ne 0\quad\text{for every integer }0\le k<q.$$

## Source or original work

    Paul D. Hanna, OEIS A391810, revision 39 (3 February 2026), COMMENT (C.11), the clause beginning “the first zero in row n”. The companion clause at the start of (C.11) asserts vanishing at the next prime.

## Definitions and assumptions

    For each integer $n\ge 1$, expand the bilateral series formally at $x=0$ over $\mathbb Q((x))$, using inverses for negative integer powers.
    
    $$S_n(x)=\sum_{j\in\mathbb Z}x^j(1-x^j)^{n+j},\qquad T(n,k)=[x^{-k}]S_n(x).$$
    
    The original row index is $n$, and its integer columns are $0\le k\le B_n$ with $B_n=\left\lfloor (n+1)/2\right\rfloor^2$. Column $0$ is the coefficient of $x^0$. The prime counting function $\pi(n)$ counts primes at most $n$, and $\operatorname{prime}(m)$ is the $m$th prime, starting with $\operatorname{prime}(1)=2$.
