# A power saving for Ramsey size linearity in Erdős problem 568

**[Erdős #568](https://www.erdosproblems.com/568) remains open.** This repository proves a general exponent of $497/332 = 3/2 - 1/332$ and gives a sufficient condition for exponent one.

The question of [Erdős, Faudree, Rousseau and Schelp (EFRS93), Question 3](https://doi.org/10.1017/S096354830000078X) concerns the ordinary two-colour vertex Ramsey number $R(G,H)$. This is the least order at which every graph contains $G$ or its complement contains $H$. Copies need only preserve edges. Suppose a fixed finite simple graph $G$ satisfies a linear bound against all trees and a quadratic bound against all cliques. Must $R(G,H)=O_G(m)$ for every graph $H$ with $m$ edges and no isolated vertices?

## Two theorems in [E568.lean](E568.lean)

**Power bound.** `E568.erdos_568_partial` assumes just the quadratic clique test. There is one real $c_2>0$ such that $R(G,K_t)\le c_2 t^2$ for every natural $t$. Then there is a positive integer $K_G$ such that for every finite simple graph $H$ without isolated vertices, with $m=|E(H)|$,

$$
R(G,H)^{332}\le K_G\,m^{497}.
$$

This includes the empty target. The exponent is uniform over all qualifying finite $G$. The constant can depend on $G$. The proof uses no tree hypothesis.

**Conditional linear bound.** `E568.linear_of_two_scale` proves `E568.TwoScaleCondition G → G.IsRamseySizeLinear`. Condition (TS) asks for one positive integer $c$ such that for every positive integer $n$ and every $G$-free graph $F$ on $n^2$ vertices, there are sets $S\subseteq Z\subseteq V(F)$ and a natural number $D$ with

$$
n^2\le c|Z|,\qquad \Delta(F[Z])\le D\le c|S|,\qquad n\,\Delta(F[S])\le c|S|.
$$

The degree requirements are pointwise on the indicated sets. The proof gives the linear constant $256c^2$ by taking $n=8c\lceil\sqrt m\rceil$ for $m>0$. **Deriving (TS) from the hypotheses of #568 remains a gap.** Failure of this sufficient condition alone would not refute #568.

## How the power saving arises

1. A deletion argument using the clique test shows that $G$ is 3-degenerate. In particular there is an ordering with at most three earlier neighbours per vertex.
2. In a red $G$-free host the clique test forces large independent sets in every large subset. Counting ordered independent tuples by vertex deletion yields a sparse subset. A two-scale embedding places high-degree target vertices there and the rest in a larger set. If a blue $H$ is absent, every sufficiently large subset must therefore span many red edges.
3. Count complete multipartite arrays with four ordered entries per column, allowing repetitions within a column. Ratios of successive counts control common neighbourhoods. After three steps the loss in powers of $m$ for a proposed saving $\delta$ is $124\delta$. Counting arrays with a bad column costs a cubic factor because an embedding step has at most three earlier neighbours.
4. The resulting exponent margin is $4(3/2-125\delta)-3(3/2-\delta)=3/2-497\delta$. It must be positive. The cutoff $3/994$ is strict. The chosen $\delta=1/332$ leaves margin $1/332$ before absorbing constants. The [counting note](checks/count/proof.md) explains how integer scales implement this in Lean.

## Prior work and scope

[Daniel Seijo, Theorem 1](https://github.com/palmentropyc/erdos-568-c/blob/0a4feeada9a5f1ad6fc1270b554ff00fb948ffda/PROOF.md) obtained the general exponent $1.499$. This proof adapts his finite forbidden graph argument. The general exponent here is approximately $1.496988$. Seijo's stronger bounds for three-colourable $G$ and for **bipartite $G$** still apply. The latter is $O_G(m^{18/13}(\log(2m))^{24/13})$. His [companion result for families](https://github.com/palmentropyc/erdos-568/blob/76155300a0c1e0c022e206d768251a65749b2f5a/PROOF.md) treats a different quantifier over forbidden graphs.

The method draws on [Daniil Demin's sparsification](https://zenodo.org/records/25081176), C. Davis's nested sparse sets and deletion-dependent bounds as credited in Seijo's paper, and [Fox and Sudakov's common-neighbourhood method](https://arxiv.org/abs/0803.1860). The proof here uses a polynomial potential for independent tuples and replaces nested random sampling by ratios of multipartite counts. Lean proves the combinatorial inputs internally.

Two further references help explain the limits of these approaches.

- [Alon's triangle-free Ramsey graphs](https://web.math.princeton.edu/`nalon/PDFS/r3k1.pdf) illustrate why density alone need not force a red triangle. The finite spectral check uses an Alon-type Cayley graph over $\mathbb F_{32}^3$. It provides no missing blue target.
- [OpenAI math, problem 184](https://github.com/openai/math/blob/main/lean/docs/184.md) gives independence number at least $c_r N\log(d)/d$ for fixed $r\ge4$ in a $K_r$-free graph on $N$ vertices of average degree $d\ge2$. For a $G$-free host one can take $r=\max(4,|V(G)|)$. At $d=N^{2/3}$ the bound is only of order $N^{1/3}\log N$, insufficient by itself to supply an independent set of order $d$ for (TS). This observation is separate from the formal proof.

## Reproduce

Use Linux with Git, Bash, GNU coreutils, Python 3.10+ and [Elan](https://github.com/leanprover/elan). Run from the repository root with network access on the first run.

```sh
./verify.sh
```

Elan selects **Lean 4.36.0**. The manifest pins Mathlib and Formal Conjectures. The script checks `SHA256SUMS`, scans the local Lean sources for proof placeholders and native decision procedures, fetches the required Mathlib oleans via `lake exe cache get` on a fresh checkout, builds `E568`, and runs `lake env leanchecker E568`. It verifies the package revisions and the Git blobs of the pinned [problem](https://github.com/google-deepmind/formal-conjectures/blob/d3b74b2516d5aff14ed558968a7459b6718af234/FormalConjectures/ErdosProblems/568.lean) and [Ramsey definitions](https://github.com/google-deepmind/formal-conjectures/blob/d3b74b2516d5aff14ed558968a7459b6718af234/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean#L88-L124).

[Statements.lean](checks/Statements.lean) checks the two theorem types and prints axioms for both results and five supporting lemmas. Each must report exactly `propext`, `Classical.choice` and `Quot.sound`. The quadratic hypothesis matches the upstream text verbatim. The conditional conclusion uses the imported upstream definition. Neither theorem has the full type of `Erdos568.erdos_568`, and the proof never imports the open problem.

For the finite checks alone run `./checks/finite.sh`. Both programs use the Python standard library. The [counting verifier](checks/count/verify.py) enumerates 1,099 labelled graphs of orders one through five. The [spectral verifier](checks/spectral/verify.py) checks particular recurrences, parameter choices, algebraic graphs and a 32,768-vertex spectral example. The script compares the computed constants with the checked-in JSON files and runs positive controls and planted faults. These diagnostics are independent of the Lean proof.

## Citation and licence

Nicolas Fernando Martini · <nmartini.dev@gmail.com> · v0.1.0

See [CITATION.cff](CITATION.cff) and the [Apache 2.0 licence](LICENSE).
