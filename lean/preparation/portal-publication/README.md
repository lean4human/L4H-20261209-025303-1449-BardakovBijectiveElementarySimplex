# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bardakov et al. Question 10.1 on bijective elementary simplex solutions on groups

## Original statement

    Given a group $G$ and an integer $n>2$, does there exist a bijective elementary solution $R\colon G^n\to G^n$ to the set-theoretical $n$-simplex equation that is non-trivial in the sense of Question 10.1?
    
    The Lean statement asks for the exact existence criterion, namely that such an $R$ exists if and only if $G$ has an element other than its identity.

## Source or original work

    Valeriy Bardakov, Bogdan Chuzinov, Ivan Emel’yanenkov, Maxim Ivanov, Tatyana Kozlovskaya, and Vadim Leshkov. Set-theoretical solutions of simplex equations. arXiv:2206.08906v1, 2022. §10.1, p. 42, Question 10.1, its parenthesized elementary case, and the definition of trivial immediately below.

## Definitions and assumptions

    Elementary means that there is a fixed index $k$ such that $R(x)_i=x_i$ for all tuples $x$ and all $i\ne k$. A trivial map has the form $R(x)_i=x_{\sigma(i)}$ for a permutation $\sigma$ of the coordinate indices. The quantifiers range over all groups, including the one-element group, and over each integer $n>2$. The map is set-theoretical, and the active coordinate may use elements of the given group as parameters.
    
    Label the edges of the complete graph on $n+1$ ordered vertices by elements of $G$. For each vertex $v$, the operator $R_v$ acts on the $n$ incident edges, ordered by their other endpoints, and fixes the other edge labels. The equation equates the compositions of all $n+1$ vertex operators in opposite orders. This is the source's multi-index matrix $MI_n$ with the edges indexed lexicographically.
