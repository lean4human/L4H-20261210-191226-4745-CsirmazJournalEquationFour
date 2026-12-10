# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Csirmaz’s six-variable Ingleton stability inequality, equation (4)

## Original statement

    For every integer $k\ge 1$ and every fixed logarithm base $\beta>1$, give an inductive proof of the journal inequality
    $$
    q_kS+\bigl((k+1)2^k-1\bigr)A+(k-1)q_kB+U\ge 0.
    $$
    
    Establish the inequality for every almost-entropic profile and for the marginal entropy profile of every discrete joint law with finite marginal entropies, as specified below.

## Source or original work

    Laszlo Csirmaz, Revisiting the Stability of the Ingleton Inequality: A Tropicalization-Free Approach, Mathematics 14(16), 3015 (2026). DOI 10.3390/math14163015. §6, p. 11, the request for a formal inductive proof of equation (4) uniformly for integers k ≥ 1.

## Definitions and assumptions

    Use the six labels $x,y,a,b,c,d$. For a block of labels $W$, let $H(W)$ be its entropy in base $\beta$, with $H(\varnothing)=0$. Concatenation denotes union of label blocks. Write
    $$
    I(P;Q\mid W)=H(PW)+H(QW)-H(W)-H(PQW),\qquad I(P;Q)=I(P;Q\mid\varnothing).
    $$
    Set
    $$
    \begin{aligned}
    G(p,q)&=-I(x;y)+I(x;y\mid p)+I(x;y\mid q)+I(p;q),\\
    D(z)&=I(x;z\mid y)+I(y;z\mid x),\\
    T&=G(a,b)+G(c,d),\qquad A=D(a),\qquad B=D(b),\\
    U&=I(x;y\mid a),\qquad S=T+B,\qquad q_k=2^k-1 .
    \end{aligned}
    $$
    
    - For the almost-entropic case, the 63 nonempty-block coordinates of $H$ lie in the Euclidean closure of the entropy vectors of all six-variable joint laws with finite alphabets, in the same base $\beta$. The six alphabets may vary independently.
    - For the discrete case, take a single probability mass function $p$ on a sample set $\Omega$ and a readout $f:\Omega\to\prod_\ell F_\ell$, where $F_\ell$ is the alphabet of label $\ell$. For each block $W$, let $p_W$ be the pushforward of $p$ along the restriction of $f$ to $W$. Assume the family of real Shannon entropy atoms $-p_W(z)\log p_W(z)$ is summable for every $W$, using the natural logarithm and the convention $0\log 0=0$. Set $H(W)=(\log\beta)^{-1}\sum_z -p_W(z)\log p_W(z)$.
