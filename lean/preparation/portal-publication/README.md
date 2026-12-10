# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is the quantum value of balanced hypercube rendezvous strictly below its no-signalling value?

## Original statement

    Let $d,t$ be natural numbers with $t\ge 2$ and $d>2t$. In the one-step balanced rendezvous game on the $d$-dimensional hypercube, an ordered pair of vertices $(\sigma,\tau)$ is sampled uniformly from those at Hamming distance $2t$. Alice receives $\sigma$ and Bob receives $\tau$. Without communicating, they each choose exactly $t$ coordinates to flip, denoted by $A$ and $B$. They win if their updated vertices coincide, or equivalently if $A\cap B=\varnothing$ and $A\cup B=\sigma\triangle\tau$.
    
    Let $\omega_Q(d,t)$ be the supremum of the average win probability over finite-dimensional quantum strategies, with arbitrary finite local dimensions. Let $\omega_{\mathrm{NS}}(d,t)$ be the optimal average win probability over no-signalling correlations. Does
    $$\omega_Q(d,t)<\omega_{\mathrm{NS}}(d,t)$$
    hold for every such $d,t$?

## Source or original work

    Ce Wang, Quantum-assisted rendezvous on hypercubes: a quantum Bernoulli noise approach, arXiv:2610.12949v1 (9 October 2026). §7, p. 16, second paragraph, first open question. Also stated in §1, p. 2, final paragraph.

## Definitions and assumptions

    Identify a vertex with a subset of $\{0,\ldots,d-1\}$. Flips act by symmetric difference $\triangle$. Correlations give conditional probabilities $P(A,B\mid\sigma,\tau)$ for all vertex pairs and all $t$-element outputs. The average includes only the promised inputs. A no-signalling correlation is nonnegative and normalized for each input pair, and each player's marginal depends only on their own input. A finite-dimensional quantum strategy uses a shared density matrix $\rho$ on the tensor product of two finite-dimensional complex Hilbert spaces. Alice's operators $E_{\sigma,A}$ and Bob's operators $F_{\tau,B}$ are positive semidefinite and, for each local input, sum to the identity over their respective outcomes. The joint probabilities are $\operatorname{Tr}\!\bigl(\rho(E_{\sigma,A}\otimes F_{\tau,B})\bigr)$.
