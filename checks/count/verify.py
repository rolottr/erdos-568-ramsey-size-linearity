"""Finite probes for the multipartite ratio argument, with exact integer decisions."""
from fractions import Fraction
from functools import lru_cache
from hashlib import sha256
from itertools import combinations, product, permutations
from pathlib import Path
import json
import sys


def require(ok, label):
    if not ok:
        print("VIOLATION:", label)
        raise SystemExit(10)


def powers(delta):
    a = Fraction(3, 2) - delta
    loss = [0]
    for _ in range(3):
        loss.append(5 * loss[-1] + 4)
    scales = [a - x * delta for x in loss]
    margin = 4 * scales[-1] - 3 * a
    require(margin > 0, "last part too small for the bad-fiber bound")
    require(min(scales[:-1]) > 1, "density used below the cutoff")
    return loss, margin


def graph(n, mask):
    adj = [0] * n
    for bit, (i, j) in enumerate(combinations(range(n), 2)):
        if mask >> bit & 1:
            adj[i] |= 1 << j
            adj[j] |= 1 << i
    full = (1 << n) - 1
    size = [bin(s).count("1") for s in range(full + 1)]
    common = [full]
    for s in range(1, full + 1):
        common.append(common[s & (s - 1)] & adj[(s & -s).bit_length() - 1])
    multiplicity = [0, 1, 14, 36, 24, 0]
    by_set = []
    for w in range(full + 1):
        cols = []
        b = w
        while b:
            if size[b] <= 4:
                cols.append((b, multiplicity[size[b]]))
            b = (b - 1) & w
        by_set.append(cols)

    @lru_cache(None)
    def count(w, k):
        if k == 1:
            return size[w] ** 4
        return sum(mult * count(w & common[b], k - 1) for b, mult in by_set[w])

    @lru_cache(None)
    def indep(w, j):
        if not j:
            return 1
        return sum(indep(w & ~(1 << i) & ~adj[i], j - 1) for i in range(n) if w >> i & 1)

    for w in range(1, full + 1):
        min_degree = min(size[w & adj[i]] for i in range(n) if w >> i & 1)
        require(min_degree**2 <= sum(size[w & adj[i]] for i in range(n) if w >> i & 1),
                "degeneracy order")
        if n <= 4:
            for j in range(1, size[w] + 1):
                total = indep(w, j)
                deleted = 0
                for i in range(n):
                    if w >> i & 1:
                        smaller = w & ~(1 << i)
                        ab = indep(smaller, j)
                        deleted += ab
                        require(total == ab + j * indep(smaller & ~adj[i], j - 1), "vertex split")
                require(deleted == (size[w] - j) * total, "deletion sum")
        r = size[w]
        edges = sum(size[w & adj[v]] for v in range(n) if w >> v & 1)
        require(count(w, 2) * r**24 >= edges**16, "K44 density")
        for h in (1, 2):
            bad = 0
            for b, mult in by_set[w]:
                if any(size[q] <= 3 and not q & ~common[b] and size[w & common[q]] < h
                       for q in range(full + 1)):
                    bad += mult
            require(bad <= (n + 1)**3 * (h - 1)**4, "bad column union")
    if n <= 3:
        direct = sum(all(adj[u] >> v & 1 for u in xy[:4] for v in xy[4:])
                     for xy in product(range(n), repeat=8))
        require(direct == count(full, 2), "ordered K44 reference")
    return tuple(count(full, k) for k in range(1, 5))


def palette_check(n, r):
    # All unordered pairs, with loops omitted since no edge uses them.
    edges = list(combinations(range(n), 2))
    embeddings = list(permutations(range(n), 3))
    total = r**len(edges)
    reds = blues = 0
    for values in product(range(r), repeat=len(edges)):
        active = dict(zip(edges, values))
        for p in embeddings:
            relevant = [active[tuple(sorted(pair))] for pair in combinations(p, 2)]
            reds += all(x == 0 for x in relevant)
            blues += all(x != 0 for x in relevant)
    require(reds * r**3 == len(embeddings) * total, "red first moment")
    require(blues * r**3 == len(embeddings) * (r-1)**3 * total, "blue first moment")


def scales():
    # Input q=k^10. Each extra exponent in q pays the factor 4 in a step.
    d = [497000, 492995, 472970, 372845]
    for i, exponent in enumerate(d[:-1]):
        require(exponent >= 340001 and 5 * exponent >= d[i + 1] + 4 * 498001 + 1, "power step")
    require(4 * d[-1] > 3 * d[0] + 5, "final bad column")
    # Integer exponents here and below are in k.
    x, p, s = 1660004, 1660006, 3320009
    require(x + p == s + 1 and 2*x + 1 == s, "independent tuple scale")
    require(3320000 + p + 1 <= 4980010, "two-scale budget")
    for k in (6000000, 6000001, 10**7, 10**12):
        require(k > 4970001 and k >= x + p, "decay and host size")
    require(332 * d[0] == 497 * 332000, "power conversion")
    return d


def main():
    delta = Fraction(1, 332)
    if sys.argv[1:] == ["--self-test"]:
        powers(Fraction(31, 10000))
        raise SystemExit("planted violation missed")
    loss, margin = powers(delta)
    if sys.argv[1:] == ["--control"]:
        require(graph(4, 63) == (256, 1812, 528, 24), "K4 reference")
        print("CONTROL_OK")
        return
    require(not sys.argv[1:], "usage")
    scales()
    for r in (2, 3):
        palette_check(4, r)
    digest = sha256()
    cases = 0
    for n in range(1, 6):
        for mask in range(1 << (n * (n - 1) // 2)):
            row = (n, mask, *graph(n, mask))
            digest.update((json.dumps(row) + "\n").encode())
            cases += 1
    for q in (2, 3, 10, 100, 10000):
        for a in range(1, 8):
            w = q**a
            for x in (w - 1, w, w + 1, 2*w, w**2):
                require(w**20 * x**4 <= w**24 + x**24, "moment truncation")
    for n in list(range(1, 25)) + [100, 332, 332000]:
        for r in range(1, min(n, 30) + 1):
            require((n-r)*n**r <= n*(n-1)**r, "deletion normalization")
            require(n**(r-1) + (n-1)**r <= n**r, "potential increment")
            require((n+r)*(n-1)**r <= n**(r+1), "potential decay")
    print(json.dumps({"graphs": cases, "counts_sha256": digest.hexdigest(), "loss": loss,
                      "margin": str(margin), "decimal": format(float(margin), ".6f")}, sort_keys=True))
    constants = {"script": "verify.py", "script_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
                 "constants": {"delta": str(delta), "margin": str(margin), "loss": str(loss[-1])}}
    Path(__file__).with_name("constants.json").write_text(json.dumps(constants, indent=2) + "\n")


if __name__ == "__main__":
    main()
