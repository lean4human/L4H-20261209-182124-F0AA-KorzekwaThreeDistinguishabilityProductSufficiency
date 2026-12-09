# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Sufficiency of Korzekwa et al.’s product form for three-state distinguishability in dimension four

## Original statement

    Fix an orthonormal basis of $\mathbb{C}^4$. Let $\mathcal{A}_4^3$ be the set of probability vectors that are the common diagonal of three perfectly distinguishable quantum states in that basis. For $j=1,\ldots,4$, let $f^j$ be the face centre with zero in coordinate $j$ and $1/3$ in every other coordinate.
    
    For arbitrary real $a,b\in[0,1]$, define the probability vector from Eq. (30) by
    
    $$p(a,b)=ab f^1+a(1-b) f^2+(1-a)b f^3+(1-a)(1-b) f^4.$$
    
    Does $p(a,b)\in\mathcal{A}_4^3$ hold for every such pair $(a,b)$?

## Source or original work

    Korzekwa, Czachórski, Puchała and Życzkowski, “Distinguishing classically indistinguishable states and channels”, arXiv:1812.09083v3 (2019), § III.B, Eq. (30), p. 6. This inclusion is implicit in the description of the conjectured exact region in Fig. 2(c), p. 7, and the opening of Appendix C, p. 18. Appendix C.3, pp. 20–21, gives numerical evidence. The face centres here are indexed by the locations of their zeros.

## Definitions and assumptions

    A probability vector has real coordinates $p_k\ge 0$ with $\sum_{k=1}^4p_k=1$. The parameters $a$ and $b$ vary independently over the closed interval $[0,1]$. Each state $\rho_i$ is a positive semidefinite complex $4\times 4$ matrix with $\operatorname{tr}(\rho_i)=1$. The states may be pure or mixed. Their supports must be pairwise orthogonal, equivalently $\rho_i\rho_j=0$ whenever $i\ne j$. For every $i$ and $k$, the common diagonal condition is $(\rho_i)_{kk}=p_k$.
