# Why the exponent is 497/332

This note explains the counting step of [the Lean proof](../../E568.lean). It builds on [Daniel Seijo's Lemma 4′ and Proposition 1](https://github.com/palmentropyc/erdos-568-c/blob/0a4feeada9a5f1ad6fc1270b554ff00fb948ffda/PROOF.md), following Demin, Davis and Fox–Sudakov. Ratios of homomorphism counts replace nested sampling.

## From density to a red copy

Let $F$ be a graph on $N$ vertices. Suppose each set $W$ of $w\ge L$ vertices spans at least $w^3/M$ ordered edges, with $L,M>0$. Count ordered arrays with $k$ labelled columns of four entries each such that every cross-column pair is adjacent. Repetitions within a column are allowed. Write $C_k$ for their number, so $C_0=1$ and $C_1=N^4$.

For each $(k-1)$-column array let $W$ be the common neighbourhood of its entries. Then $C_k$ is the sum of $w^4$ over these arrays. Similarly $C_{k+1}$ is the sum of the numbers $b(W)$ of homomorphisms from $K_{4,4}$ to $F[W]$. Apply the fourth-power mean inequality first to degrees and then to common neighbourhood sizes of ordered 4-tuples. For $w\ge L$ this gives

$$
b(W)w^{24}\ge e_{\mathrm{ord}}(W)^{16}\ge w^{48}/M^{16}.
$$

Suppose $C_k\ge(2a)^4 C_{k-1}$, $a\ge L$ and $a^5\ge4bM^4$. Terms with $w<a$ contribute at most $a^4 C_{k-1}\le C_k/16$ to $C_k$. For $w\ge a$ we have $b(W)\ge(4b)^4w^4$. Summing gives $C_{k+1}\ge(2b)^4 C_k$. Iterate for $k=1,2,3$.

Let $G$ be a 3-degenerate graph on $h$ vertices. For a four-column array, write $A_i$ for the common neighbourhood of the columns other than $B_i$. Call column $i$ bad if some set $Q$ of at most three vertices in the common neighbourhood of $B_i$ has fewer than $h$ common neighbours inside $A_i$. Fix the other three columns and $Q$. All four entries of $B_i$ must lie in this intersection of size less than $h$. Encoding $Q$ by three optional vertices bounds the number of arrays bad somewhere by

$$
4 C_3 (N+1)^3 h^4.
$$

If $C_4$ exceeds this bound, choose an array with no bad column. Embed $G$ in degeneracy order, assigning each vertex to an $A_i$ whose index differs from those of its at most three earlier neighbours. Each such neighbour has an image adjacent to the whole column $B_i$. There are at least $h$ choices for the new image and fewer than $h$ have been used. This is the argument of `E568.finite_forcing`.

## Exponent calculation

A fixed $G$ passing the quadratic clique test is 3-degenerate. The Lean proof derives this by deletion and first moments in `E568.degeneracy`. See also [EFRS93](https://doi.org/10.1017/S096354830000078X) for the sparsity obstruction.

Suppose the red host is $G$-free and its complement omits an isolate-free $m$-edge graph $H$. For $m\ge2$ and $N\le m^{3/2}$, Seijo's Lemma 4′ gives the density input with $L=8m$ and $M=C m^{3/2}\log^2(2m)$. Set

$$
N=\lceil m^{3/2-\delta}\rceil,\qquad
a_1=\lfloor N/2\rfloor,\qquad
a_{j+1}=\lfloor a_j^5/(4M^4)\rfloor .
$$

Write $a_j=m^{3/2-\delta-d_j\delta+o(1)}$. The recurrence $d_{j+1}=5d_j+4$ gives $0,4,24,124$. At $\delta=1/332$ the first three exponents exceed one, so the density input applies for large $m$. The last exponent stays positive. The margin for the final fourth power over the cubic count is

$$
4(3/2-125\delta)-3(3/2-\delta)=3/2-497\delta=1/332.
$$

This beats the fixed factors and logarithms for large $m$, forcing a red $G$. For small positive $m$, use $H\subseteq K_{2m}$ and the clique test. The empty target has Ramsey number zero.

## Integer scales in Lean

The formal proof derives its own density input. With $q=k^{10}$ take $N=2q^{497000}$, $L=8q^{340000}$ and $M=q^{498001}$ for targets of at most $q^{332000}$ edges. The four array thresholds are powers of $q$ with exponents $497000,492995,472970,372845$.

For sufficiently large $k$, the clique test supplies a red independent set of size $2x$ in every set of size $s$, where $x=k^{1660004}$ and $s=k^{3320009}$. Trim the high-degree vertices from a putative low-density set, leaving a set $Z$ of size $s\le z\le k^{4970001}$. Write $I(j,W)$ for the number of ordered injective independent $j$-tuples in $W$. Summing over single vertex deletions gives $I(x,Z)s^x\ge(zx)^x$.

Take $P=k^{1660006}$, $d=k^{1660001}$ and $t=k^{1660003}$. If every subset of $Z$ of size at least $z/P$ had a vertex of relative degree greater than $1/d$, splitting tuples at such a vertex would give $I(j,W)P^j\le |W|^t z^j$ for nonempty $W\subseteq Z$ and $j\le x$. At $W=Z$ and $j=x$ the bounds imply $k^x\le z^t$, impossible since $x=kt$ and $k>4970001$. Thus `E568.sparse_set` yields $S\subseteq Z$ with $|S|P\ge z$ and maximum degree at most $|S|/d$. The two-scale embedding in `E568.host_density` now forces a blue copy of $H$, a contradiction.

The [finite checks](verify.py) include the moment inequality, bad-column bound, tuple deletion identities, colour counts on four vertices and exponent comparisons. They are separate from the kernel replay in [verify.sh](../../verify.sh).
