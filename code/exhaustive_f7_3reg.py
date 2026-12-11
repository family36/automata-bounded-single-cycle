"""
EXHAUSTIVE enumeration of ALL connected strictly 3-regular bijections in F(7, 2, 3)!
First verifies the exact count of non-isomorphic connected strictly 3-regular 7x7 hypergraphs
(without max_used_hi symmetry-breaking assumptions, just fixing row 0 = (0,1,2) which is exact by S_7),
then exhaustively solves ALL of them for F(7, 2, 3):
  - checks parity (even vs odd => proves d_min(7, 2) >= 4 if odd == 0!)
  - checks survival of Theorem A+ (v = e_k and any v != 0)
  - checks whether ANY survivor fails (R1)!
"""
import itertools, sys, time
sys.stdout.reconfigure(encoding='utf-8', errors='replace')

def is_conn(rows, n):
    vis_r = {0}; vis_c = set(); qr = [0]
    while qr:
        r = qr.pop()
        for c in range(n):
            if (rows[r] >> c) & 1 and c not in vis_c:
                vis_c.add(c)
                for r2 in range(n):
                    if r2 not in vis_r and ((rows[r2] >> c) & 1):
                        vis_r.add(r2); qr.append(r2)
    return len(vis_r) == n and len(vis_c) == n

def wl_inv(rows, n):
    rc = [0] * n; cc = [0] * n
    for _ in range(3):
        nrc = [tuple(sorted(cc[c] for c in range(n) if (rows[r] >> c) & 1)) for r in range(n)]
        ncc = [tuple(sorted(rc[r] for r in range(n) if (rows[r] >> c) & 1)) for c in range(n)]
        rmap = {v: i for i, v in enumerate(sorted(set(nrc)))}
        cmap = {v: i for i, v in enumerate(sorted(set(ncc)))}
        rc = [rmap[v] for v in nrc]; cc = [cmap[v] for v in ncc]
    ri = tuple(sorted((rc[i], tuple(sorted((rows[i] & rows[j]).bit_count() for j in range(n) if j != i))) for i in range(n)))
    cols = [sum(((rows[r] >> c) & 1) << r for r in range(n)) for c in range(n)]
    ci = tuple(sorted((cc[i], tuple(sorted((cols[i] & cols[j]).bit_count() for j in range(n) if j != i))) for i in range(n)))
    return (ri, ci)

def is_isomorphic_7(rows1, rows2):
    def col_sigs(rows):
        cols = [sum(((rows[r] >> c) & 1) << r for r in range(7)) for c in range(7)]
        return [tuple(sorted((cols[i] & cols[j]).bit_count() for j in range(7) if j != i)) for i in range(7)]
    s1 = col_sigs(rows1); s2 = col_sigs(rows2)
    if sorted(s1) != sorted(s2): return False
    cands = [[c2 for c2 in range(7) if s2[c2] == s1[c1]] for c1 in range(7)]
    target_rows = sorted(rows2)
    used = [False] * 7; perm = [0] * 7
    def dfs(c1):
        if c1 == 7:
            mapped = sorted(sum((1 << perm[c]) for c in range(7) if (r >> c) & 1) for r in rows1)
            return mapped == target_rows
        for c2 in cands[c1]:
            if not used[c2]:
                used[c2] = True; perm[c1] = c2
                if dfs(c1 + 1): return True
                used[c2] = False
        return False
    return dfs(0)

# Exact enumeration: ONLY assume row 0 = (0,1,2) (exact by S_7!), no other symmetry assumption!
t0 = time.time()
triples7 = sorted(sum(1 << c for c in comb) for comb in itertools.combinations(range(7), 3))
buckets = {}
col_cnt = [1, 1, 1, 0, 0, 0, 0]
chosen = [7]
def bt7_exact(start_idx, depth):
    if depth == 7:
        if all(c == 3 for c in col_cnt):
            if is_conn(chosen, 7):
                inv = wl_inv(chosen, 7)
                lst = buckets.get(inv)
                if lst is None:
                    buckets[inv] = [tuple(chosen)]
                elif not any(is_isomorphic_7(chosen, prev) for prev in lst):
                    lst.append(tuple(chosen))
        return
    rem = 7 - depth
    for c in range(7):
        if col_cnt[c] > 3 or col_cnt[c] + rem < 3: return
    for idx in range(start_idx, len(triples7)):
        m = triples7[idx]
        ok = True
        for c in range(7):
            if (m >> c) & 1 and col_cnt[c] == 3: ok = False; break
        if not ok: continue
        for c in range(7):
            if (m >> c) & 1: col_cnt[c] += 1
        chosen.append(m)
        bt7_exact(idx, depth + 1)
        chosen.pop()
        for c in range(7):
            if (m >> c) & 1: col_cnt[c] -= 1

bt7_exact(0, 1)
hgs7 = [hg for lst in buckets.values() for hg in lst]
print(f"EXACT connected strictly 3-regular 7x7 hypergraphs: {len(hgs7)} ({time.time()-t0:.2f}s)", flush=True)

# Build exact 3-var canonical balanced fns on 7 bits (29 per triple)
def build_exact_3var_fns_7():
    N = 128
    by_mask = {}
    info = {}
    for triple in itertools.combinations(range(7), 3):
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
            if len(ess) != 3: continue
            qcnt = sum(1 for u in (3, 5, 6) if anf[u])
            B = [0] * 7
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

def min_diff_rank_7(tup, info, only_basis=True):
    Bs = [info[m][2] for m in tup]
    vs = (1, 2, 4, 8, 16, 32, 64) if only_basis else range(1, 128)
    best = 7
    for v in vs:
        basis = []
        for i in range(7):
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

def has_r1_7(tup):
    inv = [0] * 128
    for x in range(128):
        y = 0
        for i, m in enumerate(tup):
            if (m >> x) & 1: y |= (1 << i)
        inv[y] = x
    for j in range(7):
        step = 1 << j
        acc = 127
        for y in range(128):
            if not (y & step):
                acc &= (inv[y] ^ inv[y | step])
                if acc == 0: break
        if acc != 0: return True
    return False

def parity_7(tup):
    perm = [0] * 128
    for x in range(128):
        y = 0
        for i, m in enumerate(tup):
            if (m >> x) & 1: y |= (1 << i)
        perm[x] = y
    vis = 0; nc = 0
    for i in range(128):
        if not ((vis >> i) & 1):
            nc += 1; cur = i
            while not ((vis >> cur) & 1):
                vis |= (1 << cur); cur = perm[cur]
    return (128 - nc) & 1

by_mask, info = build_exact_3var_fns_7()
ALL7 = (1 << 128) - 1

grand_bijs = grand_odd = grand_sb = grand_sa = grand_fail_r1 = 0
for idx, hg in enumerate(hgs7):
    t1 = time.time()
    pools = [by_mask[r] for r in hg]
    bijs = odd = sb = sa = fail_r1 = 0
    def solve7(d, fibs, chosen, prev_idx):
        global bijs, odd, sb, sa, fail_r1
        if d == 7:
            bijs += 1
            if parity_7(chosen):
                odd += 1
                print(f"  !!! ODD BIJECTION IN HG7 #{idx} !!!", flush=True)
            if min_diff_rank_7(chosen, info, True) >= 2:
                sb += 1
                if min_diff_rank_7(chosen, info, False) >= 2:
                    sa += 1
                    if not has_r1_7(chosen):
                        fail_r1 += 1
                        print(f"  !!! SURVIVOR FAILS R1 IN HG7 #{idx} !!!", flush=True)
            return
        target = 128 >> (d + 1)
        start = prev_idx + 1 if (d > 0 and hg[d] == hg[d - 1]) else 0
        pl = pools[d]
        for i in range(start, 29):
            m = pl[i]
            ok = True; nf = []
            for f in fibs:
                a = f & m
                if a.bit_count() != target: ok = False; break
                nf.append(a); nf.append(f ^ a)
            if ok:
                solve7(d + 1, nf, chosen + (m,), i)
    solve7(0, [ALL7], (), -1)
    grand_bijs += bijs; grand_odd += odd; grand_sb += sb; grand_sa += sa; grand_fail_r1 += fail_r1
    trs = [tuple(c for c in range(7) if (r >> c) & 1) for r in hg]
    print(f"HG7 #{idx:2d}: bijs={bijs:7d}, odd={odd}, surv(e_k)={sb:6d}, surv(any)={sa:6d}, fail_R1={fail_r1} ({time.time()-t1:.2f}s)", flush=True)

print(f"\n=== GRAND TOTAL OVER ALL {len(hgs7)} CONNECTED 3-REG HYPERGRAPHS ON n=7 ===", flush=True)
print(f"bijs={grand_bijs}, odd={grand_odd}, surv(e_k)={grand_sb}, surv(any)={grand_sa}, surv_fail_R1={grand_fail_r1}", flush=True)
