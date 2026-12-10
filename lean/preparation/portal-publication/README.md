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

    Laszlo Csirmaz, Revisiting the Stability of the Ingleton Inequality: A Tropicalization-Free Approach, Mathematics 14(16), 3015 (2026). DOI 10.3390/math14163015. §6, p. 11, the request for a formal inductive proof of equation (4) at every positive integer depth.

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

## Source attribution

Authors: Laszlo Csirmaz

Location: Mathematics 14(16), article 3015, §6, p. 11, equation (4), $k\ge 1$. DOI 10.3390/math14163015.

The pinned TrureTuring dossier attributes the journal question to Laszlo Csirmaz. TrureTuring proved the uniform inequality on the almost-entropic closure and for discrete joint laws with finite marginal entropies in pull request 40700.

Previous manuscript commit: `64076b542cde69bd23da8b3d9e26fc0a0e25e490`

## 中文题面

对任意整数 $k\ge 1$ 和任意固定的对数底 $\beta>1$，给出期刊式 (4) 的归纳证明
$$
q_kS+\bigl((k+1)2^k-1\bigr)A+(k-1)q_kB+U\ge 0.
$$

证明该不等式对下述每个几乎熵轮廓，以及对每个具有有限边缘熵的离散联合分布的边缘熵轮廓均成立。

## 中文来源说明

Laszlo Csirmaz，《Revisiting the Stability of the Ingleton Inequality: A Tropicalization-Free Approach》，Mathematics 14(16)，文章 3015（2026）。DOI 10.3390/math14163015。第 6 节，第 11 页，要求对每个正整数深度给出式 (4) 的形式化归纳证明。
