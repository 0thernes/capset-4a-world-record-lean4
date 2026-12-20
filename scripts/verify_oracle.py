#!/usr/bin/env python3
r"""
Exact-integer replay of selected data from the cap-set trial.

The tests cover flag edges and masses, pivot masks, alphabet cardinalities
and exclusions, oriented walk triples, and the bootstrap's rate and matrix
inequalities. They do not check the Lean coloring proof or derive a growth
constant from the matrix tests. See CLAIMS.md.

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
SPDX-License-Identifier: Apache-2.0
"""
import math, re, sys, time
from itertools import product

if not __debug__:
    raise SystemExit("Verification requires Python assertions. Run without -O or -OO.")
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def bdim2(s):
    return 0 if s == 0 else (2 if s == 4 else 1)


def decode_profile(idx):
    p4 = idx % 2; t = idx // 2
    p3 = t % 5; t //= 5
    p2 = t % 5; t //= 5
    p1 = t % 5; p0 = t // 5
    return (p0, p1, p2, p3, p4)


def encode_profile(p0, p1, p2, p3, p4):
    return (((p0 * 5 + p1) * 5 + p2) * 5 + p3) * 2 + p4


def is_ext2(a, b):
    return (a == 0 and b in (1, 2, 3)) or (a in (1, 2, 3) and b == 4)


def join2(a, b):
    if a == 0: return b
    if b == 0: return a
    return a if a == b else 4


def changing_block(p, q):
    if not (0 <= p < 1250 and 0 <= q < 1250):
        return None
    ps = decode_profile(p); qs = decode_profile(q)
    diffs = [i for i in range(5) if ps[i] != qs[i]]
    if len(diffs) != 1:
        return None
    d = diffs[0]
    if d < 4:
        return d if is_ext2(ps[d], qs[d]) else None
    return 4 if (ps[4] == 0 and qs[4] == 1) else None


def verify_flag_table(edges_override=None):
    if edges_override is None:
        txt = (ROOT / "CapSet4aRecord" / "FlagTable.lean").read_text(encoding="utf-8")
        m = re.search(r"def edgesByP : List \(Nat × Nat\) := \[(.*?)\]", txt, re.S)
        assert m, "edgesByP not found"
        edges = [(int(a), int(b)) for a, b in re.findall(r"\((\d+),\s*(\d+)\)", m.group(1))]
    else:
        edges = list(edges_override)

    assert len(edges) == 401, f"Expected 401 edges, got {len(edges)}"
    edge_set = set(edges)
    assert len(edge_set) == 401, "Duplicate edge!"

    # Out-degree <= 2 in one changing block, dim(p) <= 3, exact mass
    by_p = {}
    by_q = {}
    span_choices = {0: 1, 1: 7, 2: 42, 3: 168}
    mass = 0
    for p, q in edges:
        ps = decode_profile(p)
        r0, r1, r2, r3, r4 = bdim2(ps[0]), bdim2(ps[1]), bdim2(ps[2]), bdim2(ps[3]), ps[4]
        rTot = r0 + r1 + r2 + r3 + r4
        assert rTot <= 3, f"dim(p)={rTot} > 3 for edge ({p},{q})"
        d = changing_block(p, q)
        assert d is not None, f"Invalid extension edge ({p},{q})"
        by_p.setdefault(p, []).append(d)
        by_q.setdefault(q, []).append(d)
        f4 = 0
        f3 = 1 - r4
        f2 = f3 + (2 - r3)
        f1 = f2 + (2 - r2)
        f0 = f1 + (2 - r1)
        fd = (f0, f1, f2, f3, f4)[d]
        exp_val = r0*f0 + r1*f1 + r2*f2 + r3*f3 + r4*f4 + rTot + fd
        mass += (1 << exp_val) * span_choices[rTot]

    for p, ds in by_p.items():
        assert len(ds) <= 2 and len(set(ds)) == 1, f"Out-degree rule failed at p={p}: {ds}"
    for q, ds in by_q.items():
        assert len(ds) <= 2 and len(set(ds)) == 1, f"In-degree rule failed at q={q}: {ds}"

    # Exhaustive check across all 1,250 profiles with dim <= 2: no 3-cycles, bidir same block
    for p in range(1250):
        ps = decode_profile(p)
        if bdim2(ps[0]) + bdim2(ps[1]) + bdim2(ps[2]) + bdim2(ps[3]) + ps[4] > 2:
            continue
        exts = []
        for b in range(4):
            s = ps[b]
            cand = [1, 2, 3] if s == 0 else ([4] if s in (1, 2, 3) else [])
            for ns in cand:
                qs = list(ps); qs[b] = ns
                exts.append((encode_profile(*qs), b))
        if ps[4] == 0:
            exts.append((encode_profile(ps[0], ps[1], ps[2], ps[3], 1), 4))
        for ai, bi in exts:
            for aj, bj in exts:
                if ai == aj:
                    continue
                aps = decode_profile(ai); jps = decode_profile(aj)
                ab = encode_profile(join2(aps[0], jps[0]), join2(aps[1], jps[1]),
                                    join2(aps[2], jps[2]), join2(aps[3], jps[3]),
                                    1 if (aps[4] or jps[4]) else 0)
                if (ai, ab) not in edge_set:
                    continue
                if (aj, ab) in edge_set:
                    assert bi == bj, f"Cross-block bidirectional edge at p={p}: ({ai},{aj})"
                for ak, _ in exts:
                    if ak == ai or ak == aj:
                        continue
                    kps = decode_profile(ak)
                    jk = encode_profile(join2(jps[0], kps[0]), join2(jps[1], kps[1]),
                                        join2(jps[2], kps[2]), join2(jps[3], kps[3]),
                                        1 if (jps[4] or kps[4]) else 0)
                    ki = encode_profile(join2(kps[0], aps[0]), join2(kps[1], aps[1]),
                                        join2(kps[2], aps[2]), join2(kps[3], aps[3]),
                                        1 if (kps[4] or aps[4]) else 0)
                    assert not ((aj, jk) in edge_set and (ak, ki) in edge_set), f"Directed 3-cycle at p={p}"

    assert mass == 23335297024, f"Mass mismatch: {mass} != 23335297024"
    eta = Fraction(15, 16) * Fraction(mass, 1 << 36)
    assert eta == Fraction(42728205, 134217728)
    assert eta > Fraction(10661655, 33554432)
    return edges, mass, eta


def verify_pivot_code(code_override=None):
    if code_override is None:
        txt = (ROOT / "CapSet4aRecord" / "PivotCode.lean").read_text(encoding="utf-8")
        m = re.search(r"def pivotMasks : List Nat := \[(.*?)\]", txt, re.S)
        assert m, "pivotMasks not found"
        code = [int(x) for x in re.findall(r"\d+", m.group(1))]
    else:
        code = list(code_override)

    assert len(code) == 132, f"Expected 132 codewords, got {len(code)}"
    assert len(set(code)) == 132, "Duplicate codeword!"
    area_scaled = 0
    for w in code:
        assert 0 <= w < (1 << 20), f"Out of range: {w}"
        assert w.bit_count() == 10, f"Weight != 10: {w}"
        pos = [k for k in range(20) if (w >> k) & 1]
        sh = sum(pos) - 45
        assert 0 <= sh <= 18, f"Shift out of range: {sh}"
        area_scaled += 1 << (18 - sh)

    for i in range(len(code)):
        for j in range(i + 1, len(code)):
            d = (code[i] ^ code[j]).bit_count()
            assert d >= 4, f"Hamming dist {d} < 4 for ({i},{j})"

    assert area_scaled == 292302, f"Scaled area mismatch: {area_scaled}"
    area = Fraction(area_scaled, 1 << 18)
    assert area == Fraction(146151, 131072)
    assert area > Fraction(72785, 65536)

    # Exact uniform product & binomial tail lower bound for all b >= 120:
    u_prod = Fraction(1, 1)
    for i in range(1, 33):
        p = 1 << i
        u_prod *= Fraction(p - 1, p)
    u_prod *= Fraction((1 << 32) - 1, 1 << 32)
    tail120 = sum(math.comb(120, k) for k in range(10))
    e_frac = Fraction((1 << 120) - 2 * tail120, 1 << 120)
    B = Fraction(5031427, 15625000)
    assert u_prod * area * e_frac > B, "B lower bound failed!"
    assert B > Fraction(320731, 1000000)
    return code, area, B


def neg_sum_f3_7(a, b):
    res = 0; mult = 1
    for _ in range(7):
        da = a % 3; db = b % 3
        a //= 3; b //= 3
        s = (-(da + db)) % 3
        res += s * mult
        mult *= 3
    return res


def verify_alphabets_7d(listU_override=None):
    txt = (ROOT / "CapSet4aRecord" / "Alphabets7D.lean").read_text(encoding="utf-8")
    def parse_list(name):
        m = re.search(rf"def {name} : List Nat := \[(.*?)\]", txt, re.S)
        assert m, f"{name} not found"
        return [int(x) for x in re.findall(r"\d+", m.group(1))]
    listT = parse_list("listT")
    listU = parse_list("listU") if listU_override is None else list(listU_override)
    listM = parse_list("listM")
    assert len(listT) == 160 and len(set(listT)) == 160
    assert len(listU) == 200 and len(set(listU)) == 200
    assert len(listM) == 182 and len(set(listM)) == 182

    # Check U == F_3^7 \ (-T - T):
    forb_TT = {neg_sum_f3_7(a, b) for a in listT for b in listT}
    expected_U = sorted(set(range(2187)) - forb_TT)
    assert sorted(listU) == expected_U, "U != F_3^7 \\ (-T - T)!"

    # Check (-M - M) intersect U == empty:
    setU = set(listU)
    for a in listM:
        for b in listM:
            assert neg_sum_f3_7(a, b) not in setU, f"(-M-M) hits U via ({a},{b})"
    return len(listT), len(listU), len(listM)


# Independent constants for both the walk and the matrix calculation.
FF = (-4, -4, 4, 0, 8, 8)
FR = (0, 3, 1, 2, 0, -3)
H0 = (2, 2, -4, 3, -3, -3)
GF = (0, 3, 5, -2, 0, -3)
GR = (-4, -4, 2, 2, 8, 8)
H1 = (5, 3, 0, 1, -2, 0)


def verify_walk_sync(*, ff=FF, fr=FR, gr=GR, gf=GF, h0=H0, h1=H1):
    """Check WalkSync.checkTriple by testing each of the six interior bits."""
    ws = (ROOT / "CapSet4aRecord" / "WalkSync.lean").read_text(encoding="utf-8")
    m = re.search(r"def atoms27.*?\[(.*?)\]", ws, re.S)
    assert m, "atoms27 not found"
    atoms = [(int(a), int(b)) for a, b in re.findall(r"\((\d+),\s*(\d+)\)", m[1])]
    assert len(atoms) == len({r for r, _ in atoms}) == 27
    assert all(0 <= r < 256 and 0 <= k <= 6 for r, k in atoms)
    for name, values in (("scoreFF", FF), ("scoreFR", FR), ("scoreGF", GF),
                         ("scoreGR", GR), ("headH0", H0), ("headH1", H1)):
        body = ws.split("def " + name + " :", 1)[1].split("\ndef ", 1)[0]
        pairs = re.findall(r"\|\s*(\d+|_)\s*=>\s*(-?\d+)", body)
        assert pairs == [(str(k), str(v)) for k, v in enumerate(values)] + [("_", "0")], name

    tested = [0, 0, 0, 0]
    compatible = 0
    for triple in product(atoms, repeat=3):
        masks, classes = zip(*triple)
        # Bits 0 and 1 are ports. Only bits 2 through 7 filter compatibility.
        if any(sum((r >> j) & 1 for r in masks) == 2 for j in range(2, 8)):
            continue
        compatible += 1
        left = sum(r & 1 for r in masks)
        right = sum(1 - ((r >> 1) & 1) for r in masks)
        for rev, (u, v) in enumerate(((left, right), (3 - right, 3 - left))):
            assert len(set(masks)) == 1 or u == 2 or v == 1, ("witness", triple, rev)
            if u != v or u not in (1, 2):
                continue
            tested[2 * rev + u - 1] += 1
            scores = ((ff, gf), (fr, gr))[rev][u - 1]
            assert 6 not in classes, ("exceptional class", triple, rev)
            assert sum(scores[k] for k in classes) <= 0, ("score", triple, rev, u)
            if not rev:
                head = (h0, h1)[u - 1]
                assert sum(head[k] for k in classes) >= 1, ("head", triple, u)
    assert all(tested), "missing score case"
    return compatible, tested


def verify_bootstrap_and_2d(rounds_override=None, target_2d=22297149008):
    ws = (ROOT / "CapSet4aRecord" / "WalkSync.lean").read_text(encoding="utf-8")
    m = re.search(r"def atoms27.*?\[(.*?)\]", ws, re.S)
    atoms = [(int(a), int(b)) for a, b in re.findall(r"\((\d+),\s*(\d+)\)", m.group(1))]

    eta = Fraction(42728205, 134217728)
    B = Fraction(5031427, 15625000)
    S_RATE = 1 << 160
    S_STEP = 1 << 40
    K_BITS = 1120
    K_BASE = 1 << K_BITS
    K_MASK = K_BASE - 1
    clsIJ = [(0,0),(0,0),(0,1),(1,0),(1,1),(1,1),(0,1)]

    def divDown(p, q, S): return (p * S) // q
    def divUp(p, q, S): return (p * S + q - 1) // q
    def mulDown(a, b, S): return (a * b) // S
    def mulUp(a, b, S): return (a * b + S - 1) // S
    def powUp(a, S, n):
        r = S; base = a
        while n > 0:
            if n & 1: r = mulUp(r, base, S)
            n >>= 1
            if n > 0: base = mulUp(base, base, S)
        return r
    def powDown(a, S, n):
        r = S; base = a
        while n > 0:
            if n & 1: r = mulDown(r, base, S)
            n >>= 1
            if n > 0: base = mulDown(base, base, S)
        return r

    def check_rate_exact(z, x, b, c, r_int):
        assert 120 <= b and 120 <= c < 1000
        a = z * eta * b * x / 3
        w = z * c * B / (3 * b * x)
        r = Fraction(r_int, 10**13)
        rUp = divUp(r.numerator, r.denominator, S_RATE)
        rbUp = powUp(rUp, S_RATE, b)
        invAUp = divUp(a.denominator, a.numerator, S_RATE)
        lhsUp = powUp(mulUp(rbUp, invAUp, S_RATE), S_RATE, c * c - 1)
        aDn = divDown(a.numerator, a.denominator, S_RATE)
        wDn = divDown(w.numerator, w.denominator, S_RATE)
        rhsDn = mulDown(aDn, powDown(wDn, S_RATE, c), S_RATE)
        assert lhsUp < rhsDn, f"Rate test failed for b={b}, c={c}"

    def build_weights(xInt, oInt, targetInt):
        t10 = 10**10; t7 = targetInt**7
        xDn = divDown(xInt * 10**62, t7, S_STEP); xUp = divUp(xInt * 10**62, t7, S_STEP)
        oDn = divDown(oInt * 10**62, t7, S_STEP); oUp = divUp(oInt * 10**62, t7, S_STEP)
        s1Dn = divDown(t10, targetInt, S_STEP); s1Up = divUp(t10, targetInt, S_STEP)
        s2Dn = divDown(2*t10, targetInt, S_STEP); s2Up = divUp(2*t10, targetInt, S_STEP)
        def mpDn(a, n):
            r = S_STEP
            for _ in range(n): r = mulDown(a, r, S_STEP)
            return r
        def mpUp(a, n):
            r = S_STEP
            for _ in range(n): r = mulUp(a, r, S_STEP)
            return r
        wmDn = [0]*7; wmUp = [0]*6
        w0Dn = [[0]*2 for _ in range(7)]; w0Up = [[0]*2 for _ in range(6)]
        wLDn = [[0]*2 for _ in range(7)]; wLUp = [[0]*2 for _ in range(6)]
        for r, c in atoms:
            h = 1 - ((r>>4)&1); de = (r>>5)&1
            m5 = ((r>>2)&1)+((r>>3)&1)+((r>>5)&1)+((r>>6)&1)+((r>>7)&1)
            m4 = ((r>>2)&1)+((r>>3)&1)+((r>>6)&1)+((r>>7)&1)
            f5d = mulDown(mpDn(xDn, m5), mpDn(oDn, 5-m5), S_STEP)
            f5u = mulUp  (mpUp(xUp, m5), mpUp(oUp, 5-m5), S_STEP)
            f4d = mulDown(mpDn(xDn, m4), mpDn(oDn, 4-m4), S_STEP)
            f4u = mulUp  (mpUp(xUp, m4), mpUp(oUp, 4-m4), S_STEP)
            wmDn[c] += mulDown(f5d, s1Dn if h==0 else s2Dn, S_STEP)
            w0Dn[c][h] += f5d
            wLDn[c][de] += mulDown(f4d, s1Dn if h==0 else s2Dn, S_STEP)
            if c < 6:
                wmUp[c] += mulUp(f5u, s1Up if h==0 else s2Up, S_STEP)
                w0Up[c][h] += f5u
                wLUp[c][de] += mulUp(f4u, s1Up if h==0 else s2Up, S_STEP)
        def mm(A, B):
            return [[A[0][0]*B[0][0]+A[0][1]*B[1][0], A[0][0]*B[0][1]+A[0][1]*B[1][1]],
                    [A[1][0]*B[0][0]+A[1][1]*B[1][0], A[1][0]*B[0][1]+A[1][1]*B[1][1]]]
        def mpow(A, n):
            R = [[1,0],[0,1]]
            for _ in range(n): R = mm(R, A)
            return R
        Mf = [[wmDn[0]+wmDn[1], wmDn[2]+wmDn[6]], [wmDn[3], wmDn[4]+wmDn[5]]]
        Mr = [[wmDn[4]+wmDn[5], wmDn[2]+wmDn[6]], [wmDn[3], wmDn[0]+wmDn[1]]]
        Mmid = mm(mpow(Mf, 12), mpow(Mr, 13))
        tot = [[0,0],[0,0]]
        for al in range(2):
            M0 = [[w0Dn[0][al]+w0Dn[1][al], w0Dn[2][al]+w0Dn[6][al]], [w0Dn[3][al], w0Dn[4][al]+w0Dn[5][al]]]
            for de in range(2):
                ML = [[wLDn[4][de]+wLDn[5][de], wLDn[2][de]+wLDn[6][de]], [wLDn[3][de], wLDn[0][de]+wLDn[1][de]]]
                P = mm(mm(M0, Mmid), ML)
                tot[al][de] = P[0][0] + P[1][1]
        return tot, wmUp, w0Up, wLUp

    def check_walk_1d_exact(xInt, oInt, targetInt):
        tot, wmUp, w0Up, wLUp = build_weights(xInt, oInt, targetInt)
        w0Tot = max(sum(w0Up[k][0] for k in range(6)), sum(w0Up[k][1] for k in range(6)))
        assert w0Tot * (sum(wmUp) ** 25) < K_BASE, "Kronecker carry overflow!"
        def eval_loss(sh0, shF, shR, off):
            out = [[0,0],[0,0]]
            for al in range(2):
                for st in range(2):
                    p = [0, 0]
                    for k in range(6):
                        i, j = clsIJ[k]
                        if i == st and w0Up[k][al] > 0:
                            p[j] += w0Up[k][al] << (K_BITS * sh0[k])
                    for t in range(1, 26):
                        rev = (t >= 13)
                        sh = shR if rev else shF
                        q = [0, 0]
                        for k in range(6):
                            i, j = clsIJ[k]
                            u, v = (1-j, 1-i) if rev else (i, j)
                            if p[u] > 0:
                                q[v] += (p[u] * wmUp[k]) << (K_BITS * sh[k])
                        p = q
                    for de in range(2):
                        acc = 0
                        for k in range(6):
                            i, j = clsIJ[k]
                            u, v = (1-j, 1-i)
                            if v == st and wLUp[k][de] > 0:
                                lim = off - shR[k]
                                val = p[u]; ssum = 0
                                for _ in range(lim):
                                    ssum += val & K_MASK; val >>= K_BITS
                                acc += ssum * wLUp[k][de]
                        out[al][de] += acc
            return out
        L1 = eval_loss([FF[c]-H0[c]+7 for c in range(6)], [FF[c]+4 for c in range(6)], [FR[c]+3 for c in range(6)], 97)
        L2 = eval_loss([GF[c]-H1[c]+8 for c in range(6)], [GF[c]+3 for c in range(6)], [GR[c]+4 for c in range(6)], 100)
        s27 = S_STEP ** 27
        a = tot[0][0] - L1[0][0] - L2[0][0]; b = tot[0][1] - L1[0][1] - L2[0][1]
        c = tot[1][0] - L1[1][0] - L2[1][0]; d = tot[1][1] - L1[1][1] - L2[1][1]
        assert a > 0 and b > 0 and c > 0 and d > 0, "Non-positive matrix entry!"
        assert (s27 <= a) or (s27 <= d) or ((s27 - a) * (s27 - d) < b * c), "Perron criterion failed!"

    def check_walk_2d_exact(xInt, oInt, targetInt):
        tot, wmUp, w0Up, wLUp = build_weights(xInt, oInt, targetInt)
        bad = [[0,0],[0,0]]
        for al in range(2):
            for st in range(2):
                dp = [{}, {}]
                for k in range(6):
                    i, j = clsIJ[k]
                    if i == st and w0Up[k][al] > 0:
                        key = (FF[k] - H0[k], GF[k] - H1[k])
                        dp[j][key] = dp[j].get(key, 0) + w0Up[k][al]
                for t in range(1, 26):
                    rev = (t >= 13)
                    f1 = FR if rev else FF; f2 = GR if rev else GF
                    ndp = [{}, {}]
                    for k in range(6):
                        i, j = clsIJ[k]
                        u, v = (1-j, 1-i) if rev else (i, j)
                        d1, d2 = f1[k], f2[k]; wk = wmUp[k]; dst = ndp[v]
                        for (s1, s2), val in dp[u].items():
                            nk = (s1 + d1, s2 + d2)
                            dst[nk] = dst.get(nk, 0) + val * wk
                    dp = ndp
                for de in range(2):
                    acc = 0
                    for k in range(6):
                        i, j = clsIJ[k]
                        u, v = (1-j, 1-i)
                        if v == st and wLUp[k][de] > 0:
                            d1, d2 = FR[k], GR[k]; wk = wLUp[k][de]
                            sbad = sum(val for (s1, s2), val in dp[u].items() if (s1 + d1 < 0) or (s2 + d2 < 0))
                            acc += sbad * wk
                    bad[al][de] += acc
        s27 = S_STEP ** 27
        a = tot[0][0] - bad[0][0]; b = tot[0][1] - bad[0][1]
        c = tot[1][0] - bad[1][0]; d = tot[1][1] - bad[1][1]
        assert a > 0 and b > 0 and c > 0 and d > 0, "2D non-positive entry!"
        assert (s27 <= a) or (s27 <= d) or ((s27 - a) * (s27 - d) < b * c), "2D Perron failed!"

    if rounds_override is None:
        bc_txt = (ROOT / "CapSet4aRecord" / "BootstrapCert.lean").read_text(encoding="utf-8")
        rounds = []
        for idx in range(4):
            m = re.search(rf"def round{idx} : RoundCert :=\s*\{{(.*?)\}}", bc_txt, re.S)
            assert m, f"round{idx} not found"
            rounds.append({k: int(v) for k, v in re.findall(r"(\w+)\s*:=\s*(\d+)", m.group(1))})
    else:
        rounds = rounds_override

    prev_z = Fraction(2, 1)
    for idx, r in enumerate(rounds):
        z = Fraction(r["zNum"], r["zDen"])
        assert z == prev_z, f"Round {idx} chain break"
        check_rate_exact(z, Fraction(1, 22), r["bs"], r["cs"], r["sInt"])
        s = Fraction(r["sInt"], 10**13)
        D = 12 + 44 * s
        check_rate_exact(z, Fraction(1, D), r["bv"], r["cv"], r["vInt"])
        v = Fraction(r["vInt"], 10**13)
        N = 48 + 2 * D * v
        check_rate_exact(z, 4 * (1 + z) / N, r["bp"], r["cp"], r["pInt"])
        p = Fraction(r["pInt"], 10**13)
        check_rate_exact(z, Fraction(1, 16), r["bq"], r["cq"], r["qInt"])
        q = Fraction(r["qInt"], 10**13)
        assert Fraction(r["xInt"], 10**8) < N * p, f"Round {idx} X bound failed"
        assert Fraction(r["oInt"], 10**8) < 64 + 128 * q, f"Round {idx} O bound failed"
        check_walk_1d_exact(r["xInt"], r["oInt"], r["targetInt"])
        prev_z = Fraction(r["targetInt"], 10**10)
        if rounds_override is None:
            print(f"  [oracle] Round {idx}: {z.numerator}/{z.denominator} -> {r['targetInt']}/10^10 PASS (exact rational + 1D Kronecker DP)")

    if target_2d is not None:
        t2d = time.time()
        check_walk_2d_exact(rounds[-1]["xInt"], rounds[-1]["oInt"], target_2d)
        if rounds_override is None:
            print(f"  [oracle] 2D matrix test at {target_2d}/10^10 PASS ({time.time()-t2d:.2f}s)")
    return rounds


def main():
    t0 = time.time()
    print("=== STANDALONE ZERO-DEPENDENCY EXACT-INTEGER ORACLE (PILLAR 5) ===")
    edges, mass, eta = verify_flag_table()
    print(f"  [oracle] FlagTable: {len(edges)} edges, mass={mass}, eta={eta.numerator}/{eta.denominator} PASS")
    code, area, B = verify_pivot_code()
    print(f"  [oracle] PivotCode: {len(code)} codewords, min Hamming dist >= 4, area={area.numerator}/{area.denominator}, B={B.numerator}/{B.denominator} PASS")
    nT, nU, nM = verify_alphabets_7d()
    print(f"  [oracle] Alphabets7D: |T|={nT}, |U|={nU} = F_3^7 \\ (-T-T), |M|={nM}, (-M-M) cap U = empty PASS")
    compatible, tested = verify_walk_sync()
    print(f"  [oracle] WalkSync: {27**3} triples, {compatible} compatible, score tests {tested} PASS")
    rounds = verify_bootstrap_and_2d()
    assert len(rounds) == 4 and rounds[-1]["targetInt"] == 22297148816, "unexpected endpoint"
    print(f"=== ALL EXACT ORACLE CHECKS PASSED IN {time.time()-t0:.2f}s (INTEGER TESTS) ===")


if __name__ == "__main__":
    main()
