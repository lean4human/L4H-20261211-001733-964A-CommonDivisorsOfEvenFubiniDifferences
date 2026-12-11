# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Provvedi’s divisibility conjecture for even-indexed Fubini numbers

## Original statement

    For every nonnegative integer $n$, define the even-indexed Fubini number $a(n)$ by
    
    $$a(n)=\sum_{k=0}^{2n} k!\,S(2n,k).$$
    
    Prove that for every positive integer $m$,
    
    $$\left(\forall n\in\mathbb{Z}_{\ge 0},\ n>1\implies a(n+1)-a(n)\equiv 0\pmod{m}\right)\quad\Longleftrightarrow\quad m\mid 288.$$

## Source or original work

    Federico Provvedi posed this conjecture on 7 November 2020 in the comments on OEIS entry A249938. Paul D. Hanna created the entry on 20 November 2014.

## Definitions and assumptions

    $S(N,k)$ is the Stirling number of the second kind, counting partitions of an $N$-element set into $k$ nonempty blocks. In particular, $S(0,0)=1$.
