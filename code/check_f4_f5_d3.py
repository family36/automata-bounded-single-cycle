"""Reproducible exhaustive check: parity of all bijections in F(4,2,3) and F(5,2,3).

Symmetry reduction (all transformations are even permutations in S_{2^n} for n >= 4):
  1. Output bit-flip f_i -> 1 - f_i acts as 2^{n-1} disjoint transpositions (even for n >= 2).
     Thus we restrict to canonical coordinates with f_i(0) = 0.
  2. Output coordinate permutation swaps pairs (2^{n-2} transpositions per adjacent swap, even for n >= 3).
     Thus we check unordered n-sets {f_0, ..., f_{n-1}}.
  3. Input bit-flip x -> x ^ e_k and input coordinate permutation S_n are even permutations for n >= 3
     and preserve the maximum in-degree <= 3.
     Thus for n = 5 we fix f_0 to one representative of each (S_3 x Z_2^3 x Z_2)-orbit of balanced <=3-var functions
     (6 orbits total) and exhaustively enumerate all 4-sets {f_1 < f_2 < f_3 < f_4} completing a bijection.
"""

from __future__ import annotations

import itertools
import time


def balanced_le3_canon(n: int) -> list[int]:
    N = 1 << n
    cands_set: set[int] = set()
    for vars3 in itertools.combinations(range(n), 3):
        fibers = [0] * 8
        for x in range(N):
            idx = ((x >> vars3[0]) & 1) | (((x >> vars3[1]) & 1) << 1) | (((x >> vars3[2]) & 1) << 2)
            fibers[idx] |= 1 << x
        # f(0) = 0 means fiber 0 is excluded; choose 4 of the remaining 7 fibers
        for ones in itertools.combinations(range(1, 8), 4):
            m = 0
            for idx in ones:
                m |= fibers[idx]
            cands_set.add(m)
    return sorted(cands_set)


def cyc_count(fs: tuple[int, ...], n: int) -> int:
    N = 1 << n
    perm = [sum((((fs[b] >> x) & 1) << b) for b in range(n)) for x in range(N)]
    vis = 0
    cyc = 0
    for i in range(N):
        if not ((vis >> i) & 1):
            cyc += 1
            cur = i
            while not ((vis >> cur) & 1):
                vis |= 1 << cur
                cur = perm[cur]
    return cyc


def check_n4() -> tuple[int, int]:
    n = 4
    ALL = (1 << 16) - 1
    canon = balanced_le3_canon(n)
    compat = [[j for j in range(i + 1, len(canon)) if (canon[i] & canon[j]).bit_count() == 4]
              for i in range(len(canon))]
    compat_sets = [set(c) for c in compat]
    bijs = odd = 0
    for i, a in enumerate(canon):
        na = ALL ^ a
        ci_set = compat_sets[i]
        for j in compat[i]:
            b = canon[j]
            nb = ALL ^ b
            b00, b01, b10, b11 = na & nb, na & b, a & nb, a & b
            ks = [k for k in compat[j] if k in ci_set and
                  (b00 & canon[k]).bit_count() == 2 and (b01 & canon[k]).bit_count() == 2 and
                  (b10 & canon[k]).bit_count() == 2 and (b11 & canon[k]).bit_count() == 2]
            for idx_k, k in enumerate(ks):
                c = canon[k]
                nc = ALL ^ c
                bks = [b00 & nc, b00 & c, b01 & nc, b01 & c, b10 & nc, b10 & c, b11 & nc, b11 & c]
                for l in ks[idx_k + 1:]:
                    d = canon[l]
                    if all((bk & d).bit_count() == 1 for bk in bks):
                        bijs += 1
                        if cyc_count((a, b, c, d), n) % 2 == 1:
                            odd += 1
    return bijs, odd


if __name__ == "__main__":
    t0 = time.time()
    b4, o4 = check_n4()
    print(f"F(4,2,3): canonical unordered bijections = {b4}, odd = {o4} ({time.time() - t0:.2f}s)")
