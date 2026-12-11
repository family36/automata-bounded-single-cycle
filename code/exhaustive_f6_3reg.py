"""
EXHAUSTIVE enumeration of ALL connected strictly 3-regular bijections in F(6, 2, 3)!
By our Out-Degree <= 2 Theorem (and Direct Product / Disconnectedness Lemma):
  Every bijection F in F(6, 2, 3) that is NOT (strictly 3-regular AND connected) is IMMEDIATELY EVEN!
  (Because if any indeg <= 2 or outdeg <= 2, some variable has outdeg <= 2 => EVEN;
   and if strictly 3-regular and disconnected, F = F_A x F_B => EVEN.)

Step 1: Enumerate all non-isomorphic connected 6x6 0-1 matrices with row sums = 3, col sums = 3
        (equivalently, 6 triples from C(6,3)=20, allowing repeated triples, where each vertex has deg 3
        and the bipartite incidence graph is connected), up to S_6 (cols) x S_6 (rows).
Step 2: For each non-isomorphic hypergraph, exhaustively find ALL canonical bijections F in F(6,2,3)
        whose exact essential supports are those 6 triples (modulo S_6 input/output relabeling & flips;
        Wait: each canonical balanced fn with exact support = triple has 29 choices: 1 linear + 28 nonlinear!).
Step 3: Check for EVERY bijection:
        - parity (even vs odd!)
        - survival of Theorem A+ (v = e_k and any v != 0)
        - whether ANY survivor fails (R1)
        - whether ANY survivor uses Lin3 / MUX / Maj!
"""
import itertools, sys, time
sys.stdout.reconfigure(encoding='utf-8', errors='replace')

# --- Step 1: Enumerate all non-isomorphic connected 3-regular 6x6 0-1 matrices ---
def is_connected_bipartite(rows):
    # rows is tuple of 6 bitmasks of popcount 3 (over 6 cols)
    # BFS on 6 rows + 6 cols
    vis_r = {0}
    vis_c = set()
    q_r = [0]
    while q_r:
        r = q_r.pop()
        for c in range(6):
            if (rows[r] >> c) & 1 and c not in vis_c:
                vis_c.add(c)
                for r2 in range(6):
                    if r2 not in vis_r and ((rows[r2] >> c) & 1):
                        vis_r.add(r2)
                        q_r.append(r2)
    return len(vis_r) == 6 and len(vis_c) == 6

def canonical_hypergraph(rows):
    """Canonical form under S_6 column permutation + row sorting."""
    best = None
    for perm in itertools.permutations(range(6)):
        mapped = []
        for r in rows:
            nr = 0
            for c in range(6):
                if (r >> c) & 1:
                    nr |= (1 << perm[c])
            mapped.append(nr)
        mapped.sort()
        t = tuple(mapped)
        if best is None or t < best:
            best = t
    return best

def enumerate_connected_3reg_6():
    triples = [sum(1 << c for c in comb) for comb in itertools.combinations(range(6), 3)]
    # Backtrack non-decreasing 6-tuples of triples with col sums == 3
    seen = set()
    # Precompute col counts
    col_cnt = [0] * 6
    chosen = []
    def bt(start_idx, depth):
        if depth == 6:
            if all(c == 3 for c in col_cnt):
                if is_connected_bipartite(chosen):
                    seen.add(canonical_hypergraph(chosen))
            return
        rem = 6 - depth
        # Prune: no col can exceed 3, and every col must be able to reach 3
        for c in range(6):
            if col_cnt[c] > 3 or col_cnt[c] + rem < 3:
                return
        for idx in range(start_idx, len(triples)):
            m = triples[idx]
            # Check col overflow
            ok = True
            for c in range(6):
                if (m >> c) & 1 and col_cnt[c] == 3:
                    ok = False; break
            if not ok: continue
            for c in range(6):
                if (m >> c) & 1: col_cnt[c] += 1
            chosen.append(m)
            bt(idx, depth + 1)
            chosen.pop()
            for c in range(6):
                if (m >> c) & 1: col_cnt[c] -= 1
    bt(0, 0)
    return sorted(seen)

t0 = time.time()
hgs = enumerate_connected_3reg_6()
print(f"Found {len(hgs)} non-isomorphic connected strictly 3-regular 6x6 hypergraphs ({time.time()-t0:.2f}s):")
for idx, hg in enumerate(hgs):
    trs = [tuple(c for c in range(6) if (r >> c) & 1) for r in hg]
    print(f"  HG #{idx:2d}: {trs}")

# --- Step 2: Build canonical 29 functions per triple (exact support = triple) ---
def build_exact_3var_fns_6():
    N = 64
    by_mask = {}
    info = {}
    for triple in itertools.combinations(range(6), 3):
        a, b, c = triple
        tmask = (1 << a) | (1 << b) | (1 << c)
        fibers = [0] * 8
        for x in range(N):
            idx = ((x >> a) & 1) | (((x >> b) & 1) << 1) | (((x >> c) & 1) << 2)
            fibers[idx] |= (1 << x)
        lst = []
        for ones in itertools.combinations(range(1, 8), 4):
            tt8 = 0; m = 0
            for idx in ones:
                tt8 |= (1 << idx); m |= fibers[idx]
            anf = [(tt8 >> i) & 1 for i in range(8)]
            for bit in range(3):
                for u in range(8):
                    if u & (1 << bit): anf[u] ^= anf[u ^ (1 << bit)]
            ess = tuple(triple[bi] for bi in range(3) if any(anf[u] and ((u >> bi) & 1) for u in range(8)))
            if len(ess) != 3:
                continue
            # classify type: 0=Lin3, 1=TypeI (1 quad mon), 2=MUX (2 quad mons), 3=Maj (3 quad mons)
            qcnt = sum(1 for u in (3, 5, 6) if anf[u])
            B = [0] * 6
            for b1 in range(3):
                for b2 in range(b1 + 1, 3):
                    if anf[(1 << b1) | (1 << b2)]:
                        v1, v2 = triple[b1], triple[b2]
                        B[v1] |= (1 << v2); B[v2] |= (1 << v1)
            lst.append(m)
            info[m] = (ess, qcnt, B)
        assert len(lst) == 29
        by_mask[tmask] = lst
    return by_mask, info

def min_diff_rank(tup, info, only_basis=True):
    Bs = [info[m][2] for m in tup]
    vs = (1, 2, 4, 8, 16, 32) if only_basis else range(1, 64)
    best = 6
    for v in vs:
        basis = []
        for i in range(6):
            row = 0; Bi = Bs[i]; vv = v
            while vv:
                lsb = vv & -vv
                row ^= Bi[lsb.bit_length() - 1]
                vv ^= lsb
            for b in basis: row = min(row, row ^ b)
            if row:
                basis.append(row); basis.sort(reverse=True)
                if len(basis) >= best: break
        if len(basis) < best:
            best = len(basis)
            if best <= 1: return best
    return best

def has_r1(tup):
    inv = [0] * 64
    for x in range(64):
        y = 0
        for i, m in enumerate(tup):
            if (m >> x) & 1: y |= (1 << i)
        inv[y] = x
    for j in range(6):
        step = 1 << j
        acc = 63
        for y in range(64):
            if not (y & step):
                acc &= (inv[y] ^ inv[y | step])
                if acc == 0: break
        if acc != 0: return True
    return False

def parity_of(tup):
    perm = [0] * 64
    for x in range(64):
        y = 0
        for i, m in enumerate(tup):
            if (m >> x) & 1: y |= (1 << i)
        perm[x] = y
    vis = 0; nc = 0
    for i in range(64):
        if not ((vis >> i) & 1):
            nc += 1; cur = i
            while not ((vis >> cur) & 1):
                vis |= (1 << cur); cur = perm[cur]
    return (64 - nc) & 1

by_mask, info = build_exact_3var_fns_6()
ALL6 = (1 << 64) - 1

print("\n=== Step 2 & 3: Exhaustive search over ALL connected strictly 3-regular 6x6 hypergraphs ===")
grand_bijs = grand_odd = grand_surv_basis = grand_surv_any = grand_surv_fail_r1 = grand_surv_non_typeI = 0
for idx, hg in enumerate(hgs):
    t1 = time.time()
    pools = [by_mask[r] for r in hg]
    # Note: if consecutive rows in hg are identical, enforce index ordering to avoid duplicate counting!
    bijs = odd = s_basis = s_any = s_fail_r1 = s_non_t1 = 0
    def solve(d, fibs, chosen, prev_idx):
        global bijs, odd, s_basis, s_any, s_fail_r1, s_non_t1
        if d == 6:
            bijs += 1
            if parity_of(chosen):
                odd += 1
                print(f"  !!! ODD BIJECTION FOUND IN HG #{idx} !!!")
            if min_diff_rank(chosen, info, only_basis=True) >= 2:
                s_basis += 1
                if min_diff_rank(chosen, info, only_basis=False) >= 2:
                    s_any += 1
                    if not has_r1(chosen):
                        s_fail_r1 += 1
                        print(f"  !!! SURVIVOR FAILS R1 IN HG #{idx} !!!")
                    if any(info[m][1] != 1 for m in chosen):
                        s_non_t1 += 1
            return
        target = 64 >> (d + 1)
        start = prev_idx + 1 if (d > 0 and hg[d] == hg[d - 1]) else 0
        pl = pools[d]
        for i in range(start, 29):
            m = pl[i]
            ok = True; nf = []
            for f in fibs:
                a = f & m
                if a.bit_count() != target:
                    ok = False; break
                nf.append(a); nf.append(f ^ a)
            if ok:
                solve(d + 1, nf, chosen + (m,), i)
    solve(0, [ALL6], (), -1)
    grand_bijs += bijs; grand_odd += odd; grand_surv_basis += s_basis
    grand_surv_any += s_any; grand_surv_fail_r1 += s_fail_r1; grand_surv_non_typeI += s_non_t1
    print(f"HG #{idx:2d}: bijs={bijs:7d}, odd={odd}, surv(e_k)={s_basis:6d}, surv(any)={s_any:6d}, fail_R1={s_fail_r1}, nonTypeI={s_non_t1} ({time.time()-t1:.2f}s)")

print(f"\n=== GRAND TOTAL OVER ALL {len(hgs)} CONNECTED 3-REG HYPERGRAPHS ON n=6 ===")
print(f"bijs={grand_bijs}, odd={grand_odd}, surv(e_k)={grand_surv_basis}, surv(any)={grand_surv_any}, surv_fail_R1={grand_surv_fail_r1}, surv_nonTypeI={grand_surv_non_typeI}")
