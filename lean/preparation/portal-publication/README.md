# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Huynh-Vu–Zaw–Scarani Conjecture 3 on a universal threshold for genuine multipartite entanglement

## Original statement

    For the spin ensemble and state specified in the assumptions, let $J_x$ and $J_y$ be the total spin components, obtained by summing the corresponding local components tensored with identities on the other sites. For $k=0,\ldots,K-1$ define
    $$
    J_k=\cos(2\pi k/K)J_x+\sin(2\pi k/K)J_y,\qquad
    Q_K=\frac1K\sum_{k=0}^{K-1}\operatorname{pos}(J_k),\qquad
    P_K=\operatorname{Re}\operatorname{tr}(\rho Q_K).
    $$
    Here $\operatorname{pos}(J_k)$ acts on an eigenvector with eigenvalue $x$ by the weight $(1+\operatorname{sgn}(x))/2$, with $\operatorname{sgn}(0)=0$. Define the threshold by
    
    $$
    P_K^{\mathrm{conj}}=
    \begin{cases}
    \dfrac{23}{32}, & K=3,\\[4pt]
    \dfrac{69+\sqrt{181}}{128}, & K=5,\\[4pt]
    \dfrac12\left[1+2^{-(K-1)}\binom{K-1}{(K-1)/2}\dfrac{K-1}{K+1}\right], & K\ge 7.
    \end{cases}
    $$
    
    Does $P_K>P_K^{\mathrm{conj}}$ imply that $\rho$ is genuinely multipartite entangled for every such $K$, spin ensemble and state? Genuine multipartite entanglement means that $\rho$ admits no finite convex decomposition into states separable across nontrivial bipartitions. Each term may use a different bipartition. A state separable across a fixed bipartition is a finite convex mixture of products of density matrices on the two sides.

## Source or original work

    Khoi-Nguyen Huynh-Vu, Lin Htoo Zaw, and Valerio Scarani, Certification of genuine multipartite entanglement in spin ensembles with measurements of total angular momentum, Phys. Rev. A 109, 042402 (2024), arXiv:2311.00806v2. § III.D.2, Conjecture 3 and the definition of the threshold in Result 4, p. 9.

## Definitions and assumptions

    Let $K\ge 3$ be odd and $N\ge 2$. The $N$ labelled particles have arbitrary fixed spins $j_n\in\{\tfrac12,1,\tfrac32,\ldots\}$. The state $\rho$ is any positive semidefinite matrix of trace $1$ on $\bigotimes_{n=1}^N\mathbb C^{2j_n+1}$.
