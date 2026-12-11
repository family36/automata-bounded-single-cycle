"""
Independent re-verification of:
  1. Every bijection in F(4, 2, 3) is an even permutation => d_min(4, 2) >= 4.
     Explicit Hamiltonian 16-cycle in F(4, 2, 4) => d_min(4, 2) = 4.
  2. Every bijection in F(5, 2, 3) is an even permutation => d_min(5, 2) >= 4.
     Bridoux (2024) Hamiltonian 32-cycle in F(5, 2, 4) => d_min(5, 2) = 4.

Algorithm (independent of check_f4_f5_d3.py):
  - Generates balanced <=3-var Boolean functions via ANF (Mobius transform) instead of fiber-subset choice.
  - Verifies exact orbit decomposition under S_n x Z_2^n (input flips) x Z_2 (output flip).
  - Uses Walsh/XOR-span balance check (every nonzero XOR combination has popcount 2^{n-1}) instead of fiber intersection.
  - Verifies parity by counting inversions / cycle parity via disjoint-set union.
"""
from __future__ import annotations
import itertools, time, sys
sys.stdout.reconfigure(encoding='utf-8', errors='replace')


def generate_balanced_le3_via_anf(n: int) -> list[int]:
    """Enumerate all canonical (f(0)=0) balanced Boolean functions on n vars depending on <= 3 vars."""
    N = 1 << n
    half = N >> 1
    out: set[int] = set()
    # Every balanced <=3-var function with f(0)=0 has algebraic degree <= 2.
    # On 3 vars (a,b,c), ANF has 7 non-constant terms: a, b, c, ab, ac, bc, abc (no abc since balanced).
    # That's 2^6 = 64 quadratic/linear ANFs on each 3-subset; keep those of weight 4 on 3 bits.
    for a, b, c in itertools.combinations(range(n), 3):
        # Precompute monomial bitmasks over N states
        ma = sum((1 << x) for x in range(N) if (x >> a) & 1)
        mb = sum((1 << x) for x in range(N) if (x >> b) & 1)
        mc = sum((1 << x) for x in range(N) if (x >> c) & 1)
        mons = [ma, mb, mc, ma & mb, ma & mc, mb & mc]
        for coeff in range(1, 64):
            m = 0
            for bit in range(6):
                if (coeff >> bit) & 1:
                    m ^= mons[bit]
            if m.bit_count() == half:
                out.add(m)
    return sorted(out)


def perm_parity_dsu(fs: tuple[int, ...], n: int) -> int:
    """Compute parity (0=even, 1=odd) of bijection given by coordinate masks fs using DSU."""
    N = 1 << n
    parent = list(range(N))
    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    cycles = N
    for x in range(N):
        y = 0
        for b in range(n):
            if (fs[b] >> x) & 1:
                y |= (1 << b)
        rx, ry = find(x), find(y)
        if rx != ry:
            parent[rx] = ry
            cycles -= 1
    return (N - cycles) & 1


def compute_orbits_n(funcs: list[int], n: int) -> list[tuple[int, int]]:
    """Decompose canonical balanced <=3-var functions into orbits under S_n x Z_2^n (input flips) + f(0)->0 normalization."""
    N = 1 << n
    ALL = (1 << N) - 1
    fset = set(funcs)
    unvisited = set(funcs)
    orbits = []
    # Generators of S_n (adjacent transpositions) + input bit flips
    gens = []
    # Adjacent transpositions
    for i in range(n - 1):
        perm_x = []
        for x in range(N):
            bi = (x >> i) & 1
            bj = (x >> (i + 1)) & 1
            if bi != bj:
                x2 = x ^ (1 << i) ^ (1 << (i + 1))
            else:
                x2 = x
            perm_x.append(x2)
        gens.append(perm_x)
    # Single-bit input flips
    for i in range(n):
        gens.append([x ^ (1 << i) for x in range(N)])

    def apply_gen(m: int, perm_x: list[int]) -> int:
        nm = 0
        for x in range(N):
            if (m >> perm_x[x]) & 1:
                nm |= (1 << x)
        if nm & 1:  # normalize f(0) = 0 (output flip is even for n >= 2)
            nm ^= ALL
        return nm

    while unvisited:
        rep = min(unvisited)
        orb = {rep}
        queue = [rep]
        while queue:
            cur = queue.pop()
            for g in gens:
                nxt = apply_gen(cur, g)
                if nxt not in orb:
                    assert nxt in fset
                    orb.add(nxt)
                    queue.append(nxt)
        unvisited -= orb
        orbits.append((rep, len(orb)))
    return orbits


def verify_n4() -> tuple[int, int]:
    n = 4
    N = 16
    half = 8
    funcs = generate_balanced_le3_via_anf(n)
    assert len(funcs) == 126, f"Expected 126 canonical <=3-var balanced fns on n=4, got {len(funcs)}"
    k = len(funcs)
    # Adjacency by XOR weight == 8
    adj = [[j for j in range(i + 1, k) if (funcs[i] ^ funcs[j]).bit_count() == half] for i in range(k)]
    adj_set = [set(a) for a in adj]
    bijs = odd = 0
    for i in range(k):
        f0 = funcs[i]
        for j in adj[i]:
            f1 = funcs[j]
            s1 = (f0, f1, f0 ^ f1)
            c2 = [u for u in adj[j] if u in adj_set[i] and (s1[2] ^ funcs[u]).bit_count() == half]
            for idx2, u in enumerate(c2):
                f2 = funcs[u]
                s2 = (f0 ^ f2, f1 ^ f2, s1[2] ^ f2)
                for v in c2[idx2 + 1:]:
                    f3 = funcs[v]
                    if (v in adj_set[u] and
                        (s1[2] ^ f3).bit_count() == half and
                        all((x ^ f3).bit_count() == half for x in s2)):
                        bijs += 1
                        if perm_parity_dsu((f0, f1, f2, f3), n):
                            odd += 1
    return bijs, odd


def verify_n5() -> tuple[int, int, list[tuple[int, int, int, int]]]:
    n = 5
    N = 32
    half = 16
    funcs = generate_balanced_le3_via_anf(n)
    assert len(funcs) == 305, f"Expected 305 canonical <=3-var balanced fns on n=5, got {len(funcs)}"
    orbits = compute_orbits_n(funcs, n)
    assert sum(sz for _, sz in orbits) == 305
    print(f"n=5 orbit decomposition: {len(orbits)} orbits, sizes = {[sz for _, sz in orbits]}, sum = {sum(sz for _, sz in orbits)}")
    tot_bijs = 0
    tot_odd = 0
    details = []
    for orb_idx, (f0, sz) in enumerate(orbits):
        t0 = time.time()
        c1 = [m for m in funcs if m != f0 and (f0 ^ m).bit_count() == half]
        # Pairwise compatible within c1 (including f0 ^ m1 ^ m2)
        m_cnt = len(c1)
        adj = [[j for j in range(i + 1, m_cnt)
                if (c1[i] ^ c1[j]).bit_count() == half and (f0 ^ c1[i] ^ c1[j]).bit_count() == half]
               for i in range(m_cnt)]
        adj_set = [set(a) for a in adj]
        bijs = odd = 0
        for i in range(m_cnt):
            f1 = c1[i]
            f01 = f0 ^ f1
            for j in adj[i]:
                f2 = c1[j]
                span2 = (f01 ^ f2, f0 ^ f2, f1 ^ f2)
                c3 = [u for u in adj[j] if u in adj_set[i] and all((s ^ c1[u]).bit_count() == half for s in span2)]
                for idx3, u in enumerate(c3):
                    f3 = c1[u]
                    span3 = (f01 ^ f3, f0 ^ f3, f1 ^ f3, f2 ^ f3, span2[0] ^ f3, span2[1] ^ f3, span2[2] ^ f3)
                    for v in c3[idx3 + 1:]:
                        if v in adj_set[u]:
                            f4 = c1[v]
                            if all((s ^ f4).bit_count() == half for s in span3):
                                bijs += 1
                                if perm_parity_dsu((f0, f1, f2, f3, f4), n):
                                    odd += 1
        tot_bijs += bijs
        tot_odd += odd
        details.append((orb_idx, sz, bijs, odd))
        print(f"  Orbit {orb_idx} (size {sz:3d}): bijs={bijs:7d}, odd={odd} ({time.time()-t0:.2f}s)")
    return tot_bijs, tot_odd, details


def verify_upper_bounds() -> None:
    # n=4, d=4: binary counter x -> (x + 1) mod 16
    def check_ham(table, n, expected_max_d):
        N = 1 << n
        assert len(set(table)) == N
        cur = 0
        for step in range(N):
            cur = table[cur]
            if step < N - 1:
                assert cur != 0
        assert cur == 0
        max_d = 0
        for i in range(n):
            deg = 0
            for j in range(n):
                if any(((table[x] >> i) & 1) != ((table[x ^ (1 << j)] >> i) & 1) for x in range(N)):
                    deg += 1
            max_d = max(max_d, deg)
        assert max_d == expected_max_d, f"got {max_d}, expected {expected_max_d}"
        return max_d

    t4 = [(x + 1) % 16 for x in range(16)]
    print(f"Upper bound witness n=4: binary counter mod 16 -> Hamiltonian 16-cycle, degree = {check_ham(t4, 4, 4)}")

    # n=5, d=4: Bridoux (2024) from arXiv:2501.03175v3 p. 7
    def bridoux(x: int) -> int:
        x1 = (x >> 0) & 1
        x2 = (x >> 1) & 1
        x3 = (x >> 2) & 1
        x4 = (x >> 3) & 1
        x5 = (x >> 4) & 1
        f1 = ((1 - x2) & (1 - x3)) | ((1 - x4) & x5) | ((1 - x3) & x4 & (1 - x5))
        f2 = ((1 - x1) & (1 - x3)) | (x1 & x3 & x4) | ((1 - x1) & (1 - x4) & x5) | ((1 - x1) & x4 & (1 - x5)) | (x3 & x4 & (1 - x5))
        f3 = ((1 - x1) & (1 - x2) & x4) | (x1 & x2 & x5) | ((1 - x1) & (1 - x2) & x5) | (x1 & (1 - x2) & (1 - x5)) | ((1 - x2) & x4 & (1 - x5)) | ((1 - x1) & x2 & (1 - x4) & (1 - x5))
        f4 = ((1 - x1) & x2 & x3) | (x1 & (1 - x2) & x3) | ((1 - x1) & x2 & (1 - x5)) | (x1 & (1 - x2) & (1 - x5)) | (x1 & (1 - x3) & (1 - x5)) | (x2 & (1 - x3) & (1 - x5)) | ((1 - x1) & (1 - x2) & (1 - x3) & x5)
        f5 = (x2 & x3) | (x1 & x2 & x4) | ((1 - x1) & x2 & (1 - x4)) | (x1 & (1 - x3) & x4) | ((1 - x2) & (1 - x3) & x4)
        return f1 | (f2 << 1) | (f3 << 2) | (f4 << 3) | (f5 << 4)
    t5 = [bridoux(x) for x in range(32)]
    print(f"Upper bound witness n=5: Bridoux (2024) -> Hamiltonian 32-cycle, degree = {check_ham(t5, 5, 4)}")


if __name__ == "__main__":
    t0 = time.time()
    verify_upper_bounds()
    b4, o4 = verify_n4()
    print(f"Independent F(4,2,3): bijs={b4}, odd={o4} ({time.time()-t0:.2f}s)")
    b5, o5, _ = verify_n5()
    print(f"Independent F(5,2,3): total bijs across 6 orbits={b5}, odd={o5} (total {time.time()-t0:.2f}s)")
