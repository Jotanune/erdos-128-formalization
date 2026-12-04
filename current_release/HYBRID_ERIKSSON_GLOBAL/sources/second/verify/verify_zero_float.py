"""
Independent, 100% ZERO-FLOAT, pure Python stdlib verifier for the exact rational
N = 8 Flag Algebra certificate of Erdos Problem #128 (4-Seed 2K2 Matching-Intersection):
  beta(G) <= 31/1250 = 248/10000 = 0.0248  (< 1/40 = 0.0250)

Strict guarantees:
  - Uses ONLY Python standard library (fractions.Fraction, arbitrary-precision int).
  - ZERO floating-point literals, ZERO calls to float(), ZERO numpy/scipy/cvxpy.
  - Self-audits its own AST for 0 float literals and 0 float names before verifying.
  - Generates all 410 unlabeled triangle-free graphs on N=8 from scratch (OEIS A006785).
  - Forms every PSD matrix constructively as Q = V^T V in exact original flag coordinates.
  - Clears all pre-aggregated rational coefficients to a single exact integer LCM denominator
    so every inner loop executes in pure arbitrary-precision Python `int` arithmetic!
  - Independently verifies bipartiteness of every rule flagged with is_bip=True.
  - Verifies nonnegativity of all linear/density multipliers, diamond condition |delta|+|kap|<=1/2,
    and exact strict negativity L(H) <= -eps < 0 on EVERY SINGLE one of the 410 graphs!
"""

import ast
import hashlib
import itertools
import json
import os
import sys
import time
from fractions import Fraction
from math import lcm


def ast_audit_self():
    src_path = os.path.abspath(__file__)
    with open(src_path, "r", encoding="utf-8") as f:
        tree = ast.parse(f.read(), filename=src_path)
    bad = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            bad.append(f"float literal at line {node.lineno}: {node.value!r}")
        elif isinstance(node, ast.Name) and node.id == "float":
            bad.append(f"float name at line {node.lineno}")
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            mods = [a.name for a in node.names] if isinstance(node, ast.Import) else [node.module or ""]
            for m in mods:
                if any(m.startswith(forb) for forb in ("numpy", "scipy", "cvxpy", "mpmath", "sympy")):
                    bad.append(f"forbidden import at line {node.lineno}: {m}")
    assert not bad, f"AST audit failed: {bad}"
    print("[AST AUDIT] ZERO_FLOAT_AST_CLEAN (0 float literals, 0 float names, pure stdlib)", flush=True)


def mask_to_adj(n, mask, pairs):
    adj = [[0] * n for _ in range(n)]
    for idx, (i, j) in enumerate(pairs):
        if (mask >> idx) & 1:
            adj[i][j] = adj[j][i] = 1
    return adj


def has_triangle(n, adj):
    for i in range(n):
        Ai = adj[i]
        for j in range(i + 1, n):
            if Ai[j]:
                Aj = adj[j]
                for k in range(j + 1, n):
                    if Ai[k] and Aj[k]:
                        return True
    return False


def canon_graph(n, adj):
    degs = [sum(adj[i]) for i in range(n)]
    if sum(degs) == 0:
        return 0
    sigs = [(degs[i], tuple(sorted(degs[j] for j in range(n) if adj[i][j]))) for i in range(n)]
    by_sig = {}
    for v, s in enumerate(sigs):
        by_sig.setdefault(s, []).append(v)
    groups = [by_sig[s] for s in sorted(by_sig.keys())]
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    best = None

    def rec(gi, cur):
        nonlocal best
        if gi == len(groups):
            m = 0
            for idx, (i, j) in enumerate(pairs):
                if adj[cur[i]][cur[j]]:
                    m |= 1 << idx
            if best is None or m < best:
                best = m
            return
        for perm in itertools.permutations(groups[gi]):
            rec(gi + 1, cur + list(perm))

    rec(0, [])
    return best


def canon_flag(n, t, adj):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    sig_groups = {}
    for v in range(t, n):
        pat = tuple(adj[v][u] for u in range(t))
        d = sum(adj[v])
        sig_groups.setdefault((pat, d), []).append(v)
    groups = [sig_groups[s] for s in sorted(sig_groups.keys())]
    best = None

    def rec(gi, cur):
        nonlocal best
        if gi == len(groups):
            m = 0
            for idx, (i, j) in enumerate(pairs):
                if adj[cur[i]][cur[j]]:
                    m |= 1 << idx
            if best is None or m < best:
                best = m
            return
        for perm in itertools.permutations(groups[gi]):
            rec(gi + 1, cur + list(perm))

    rec(0, list(range(t)))
    return best


def gen_tf_graphs_up_to(N):
    all_g = {1: ([0], [[[0]]])}
    for k in range(2, N + 1):
        seen = {}
        pairs = [(i, j) for i in range(k) for j in range(i + 1, k)]
        for padj in all_g[k - 1][1]:
            for bits in range(1 << (k - 1)):
                nbrs = [i for i in range(k - 1) if (bits >> i) & 1]
                tri = False
                for a in range(len(nbrs)):
                    for b in range(a + 1, len(nbrs)):
                        if padj[nbrs[a]][nbrs[b]]:
                            tri = True
                            break
                    if tri:
                        break
                if tri:
                    continue
                adj = [[0] * k for _ in range(k)]
                for i in range(k - 1):
                    for j in range(k - 1):
                        adj[i][j] = padj[i][j]
                for i in nbrs:
                    adj[i][k - 1] = adj[k - 1][i] = 1
                c = canon_graph(k, adj)
                if c not in seen:
                    seen[c] = mask_to_adj(k, c, pairs)
        keys = sorted(seen.keys())
        all_g[k] = (keys, [seen[k0] for k0 in keys])
    return all_g


def gen_tf_flags(ell, t, type_adj):
    pairs = [(i, j) for i in range(ell) for j in range(i + 1, ell) if j >= t]
    all_pairs = [(i, j) for i in range(ell) for j in range(i + 1, ell)]
    seen = {}
    for bits in range(1 << len(pairs)):
        adj = [[0] * ell for _ in range(ell)]
        for i in range(t):
            for j in range(t):
                adj[i][j] = type_adj[i][j]
        for idx, (i, j) in enumerate(pairs):
            if (bits >> idx) & 1:
                adj[i][j] = adj[j][i] = 1
        if has_triangle(ell, adj):
            continue
        c = canon_flag(ell, t, adj)
        if c not in seen:
            seen[c] = mask_to_adj(ell, c, all_pairs)
    keys = sorted(seen.keys())
    return keys, [seen[k0] for k0 in keys]


def gram_int(V, n):
    Q = [[0] * n for _ in range(n)]
    for row in V:
        assert len(row) == n
        nz = [(i, row[i]) for i in range(n) if row[i] != 0]
        for i, ri in nz:
            qi = Q[i]
            for j, rj in nz:
                qi[j] += ri * rj
    return Q


def frac_dec(fr, digits=10):
    sign = "-" if fr < 0 else ""
    fr = abs(fr)
    scaled = (fr.numerator * (10 ** digits)) // fr.denominator
    ip = scaled // (10 ** digits)
    fp = scaled % (10 ** digits)
    return f"{sign}{ip}.{fp:0{digits}d}"


def check_bipartite_pattern_set(t_sz, ta, pats):
    valid = []
    for p in pats:
        ok = True
        for a in range(t_sz):
            if (p >> a) & 1:
                for b in range(a + 1, t_sz):
                    if ((p >> b) & 1) and ta[a][b]:
                        ok = False
        if ok:
            valid.append(p)
    for a in range(t_sz):
        for b in range(a, t_sz):
            if all((((p >> a) & 1) or ((p >> b) & 1)) for p in valid):
                return True
    return False


def up_coeffs_exact(beta, delta, kap, lam, is_bip):
    half = Fraction(1, 2)
    assert lam > 0, f"lam must be > 0, got {lam}"
    assert abs(delta) + abs(kap) <= half, f"outside diamond: |{delta}| + |{kap}| > 1/2"
    alpha = half + delta
    w0 = half - delta
    if is_bip:
        assert kap >= 0, f"Mantel-Bipartite requires kap >= 0, got {kap}"
        Mmax = half - 8 * beta
        assert Mmax >= 0
        den = Mmax + 2 * w0 * beta * lam
        theta = (Mmax / den) if den > 0 else Fraction(1)
    else:
        theta = Fraction(1)
    a2 = theta / (2 * lam)
    a1 = Fraction(1) - theta
    a0 = half * theta * lam
    return (
        Fraction(1) - alpha,      # 0: rU
        alpha,                    # 1: rD
        half * a0,                # 2: rho
        -4 * beta * a0 - 2 * beta,# 3: 1
        -4 * beta * a1,           # 4: s
        -4 * beta * a2 - 2 * beta,# 5: s2
        kap,                      # 6: srDmU
        -kap + half * a2,         # 7: s2rho
        -delta + half * a1,       # 8: srho
    )


def scale_nested_to_int(obj, G):
    if isinstance(obj, Fraction):
        v = obj * G
        assert v.denominator == 1
        return v.numerator
    return [scale_nested_to_int(x, G) for x in obj]


def collect_denoms(obj, acc):
    if isinstance(obj, Fraction):
        acc.append(obj.denominator)
    else:
        for x in obj:
            collect_denoms(x, acc)


def verify_n8(cert_path, return_L=False):
    t_start = time.monotonic_ns()
    with open(cert_path, "rb") as f:
        raw = f.read()
    sha = hashlib.sha256(raw).hexdigest()
    cert = json.loads(raw.decode("utf-8"))
    assert cert["N"] == 8 and cert["scale"] == 40320
    SCALE = 40320
    D = int(cert["denom"])
    D2 = D * D
    beta = Fraction(int(cert["beta_num"]), int(cert["beta_den"]))
    assert beta < Fraction(1, 40), f"Expected beta < 1/40, got {beta}"

    print(f"[N=8 Zero-Float Verifier] cert={os.path.basename(cert_path)}", flush=True)
    print(f"  SHA-256: {sha}", flush=True)
    print(f"  Target bound: beta <= {beta} = {frac_dec(beta, 6)} (< 1/40 = 0.025000)", flush=True)

    all_g = gen_tf_graphs_up_to(8)
    counts = [len(all_g[k][0]) for k in range(1, 9)]
    assert counts == [1, 2, 3, 7, 14, 38, 107, 410], f"OEIS A006785 mismatch: {counts}"
    keys8, adjs8 = all_g[8]
    M = 410

    rule3_specs = cert["rule3_specs"]
    rule4_specs = cert["rule4_specs"]
    for rs in rule3_specs:
        if rs["is_bip"]:
            assert check_bipartite_pattern_set(3, all_g[3][1][rs["ti"]], rs["pats"]), f"t3 rule {rs['name']} not bipartite!"
    for rs in rule4_specs:
        if rs["is_bip"]:
            assert check_bipartite_pattern_set(4, all_g[4][1][rs["ti"]], rs["pats"]), f"t4 rule {rs['name']} not bipartite!"
    print("  [BIPARTITE AUDIT] All Mantel-Bipartite rules independently proved 2-neighborhood-covered!", flush=True)

    alpha_rho = Fraction(int(cert["alpha_rho_int"]), D2)
    assert alpha_rho >= 0

    Q_blocks = {}
    total_sos_sq = 0
    for sb in cert["sos_blocks"]:
        Q_blocks[sb["label"]] = gram_int(sb["V_int"], int(sb["nf"]))
        total_sos_sq += len(sb["V_int"])

    K2_adj = [[0, 1], [1, 0]]
    fK2_4_keys, _ = gen_tf_flags(4, 2, K2_adj)
    fK2_4_map = {k: i for i, k in enumerate(fK2_4_keys)}
    nK2 = len(fK2_4_keys); assert nK2 == 10

    E2_adj = [[0, 0], [0, 0]]
    fE2_4_keys, _ = gen_tf_flags(4, 2, E2_adj)
    fE2_4_map = {k: i for i, k in enumerate(fE2_4_keys)}
    nE2 = len(fE2_4_keys); assert nE2 == 15

    K1_adj = [[0]]
    fK1_4_keys, _ = gen_tf_flags(4, 1, K1_adj)
    fK1_4_map = {k: i for i, k in enumerate(fK1_4_keys)}
    nK1 = len(fK1_4_keys); assert nK1 == 12

    Q_k2 = gram_int(cert["k2_sos_V_int"], nK2) if cert["k2_sos_V_int"] else [[0] * nK2 for _ in range(nK2)]
    Q_sh = gram_int(cert["she_sos_V_int"], 3) if cert["she_sos_V_int"] else [[0] * 3 for _ in range(3)]
    Q_v4 = gram_int(cert["ne_v4_sos_V_int"], nE2) if cert["ne_v4_sos_V_int"] else [[0] * nE2 for _ in range(nE2)]
    Q_v6s = gram_int(cert["ne_v6_sos_V_int"], 4) if cert["ne_v6_sos_V_int"] else [[0] * 4 for _ in range(4)]
    Q_v9 = gram_int(cert["v9_2k2_sos_V_int"], 9) if cert["v9_2k2_sos_V_int"] else [[0] * 9 for _ in range(9)]

    v6_lin = [Fraction(int(v), D2) for v in cert["ne_v6_lin_int"]]
    assert len(v6_lin) == nE2 and all(v >= 0 for v in v6_lin)
    k1_lin = [Fraction(int(v), D2) for v in cert["k1_ex_lin_int"]]
    assert len(k1_lin) == nK1 and all(v >= 0 for v in k1_lin)
    v8_2k2_a = Fraction(int(cert["v8_2k2_a_int"]), D2)
    v8_2k2_b = Fraction(int(cert["v8_2k2_b_int"]), D2)
    assert v8_2k2_a >= 0 and v8_2k2_b >= 0

    # Pre-aggregate all UP & Quartic families in exact Fraction, then scale to common int denominator!
    e2_lin_agg = [[Fraction(0)] * nE2 for _ in range(9)]
    for nt in cert["e2_lin_terms"]:
        lam = Fraction(int(nt["lam"][0]), int(nt["lam"][1]))
        delta = Fraction(int(nt["delta"][0]), int(nt["delta"][1]))
        kap = Fraction(int(nt["kap"][0]), int(nt["kap"][1]))
        ys = [Fraction(int(v), D2) for v in nt["y_int"]]
        assert len(ys) == nE2 and all(v >= 0 for v in ys)
        cs = up_coeffs_exact(beta, delta, kap, lam, is_bip=True)
        for ci in range(9):
            cval = cs[ci]
            if cval:
                for fi in range(nE2):
                    if ys[fi]: e2_lin_agg[ci][fi] += cval * ys[fi]

    e2_sos_agg = [[[Fraction(0)] * 4 for _ in range(4)] for _ in range(9)]
    total_rooted_sq = len(cert["k2_sos_V_int"]) + len(cert["she_sos_V_int"]) + len(cert["ne_v4_sos_V_int"]) + len(cert["ne_v6_sos_V_int"]) + len(cert["v9_2k2_sos_V_int"])
    for nt in cert["e2_sos_terms"]:
        lam = Fraction(int(nt["lam"][0]), int(nt["lam"][1]))
        delta = Fraction(int(nt["delta"][0]), int(nt["delta"][1]))
        kap = Fraction(int(nt["kap"][0]), int(nt["kap"][1]))
        Q_m = gram_int(nt["V_int"], 4)
        total_rooted_sq += len(nt["V_int"])
        cs = up_coeffs_exact(beta, delta, kap, lam, is_bip=True)
        for ci in range(9):
            cval = cs[ci]
            if cval:
                mat = e2_sos_agg[ci]
                for a in range(4):
                    for b in range(4):
                        if Q_m[a][b]:
                            mat[a][b] += cval * Fraction(Q_m[a][b], D2)

    # Symmetrize e2_sos_agg: S[ci][a][b] = mat[a][b] + mat[b][a]
    e2_sos_sym = [[[e2_sos_agg[ci][a][b] + e2_sos_agg[ci][b][a] for b in range(4)] for a in range(4)] for ci in range(9)]

    e2q_agg = [Fraction(0)] * 10
    for nt in cert["e2q_terms"]:
        t = Fraction(int(nt["t"][0]), int(nt["t"][1]))
        delta = Fraction(int(nt["delta"][0]), int(nt["delta"][1]))
        kap = Fraction(int(nt["kap"][0]), int(nt["kap"][1]))
        y = Fraction(int(nt["y_int"]), D2)
        assert t > 0 and y >= 0 and abs(delta) + abs(kap) <= Fraction(1, 2)
        q0 = t * (1 + 2 * t) / (2 * (1 + t) * (1 + t))
        q2 = (1 + 2 * t + 3 * t * t) / (2 * t * (1 + t) * (1 + t))
        q4 = Fraction(-1) / (2 * t * (1 + t) * (1 + t))
        alpha = Fraction(1, 2) + delta
        c_list = [
            -4 * beta * q0 - 2 * beta,
            -4 * beta * q2 - 2 * beta,
            -4 * beta * q4,
            Fraction(1, 2) * q0,
            Fraction(1, 2) * q2 - kap,
            Fraction(1, 2) * q4,
            Fraction(1) - alpha,
            alpha,
            kap,
            -delta,
        ]
        for ci in range(10):
            e2q_agg[ci] += y * c_list[ci]

    t3_agg = [[[Fraction(0)] * 6 for _ in range(9)] for _ in range(len(rule3_specs))]
    t3_active = [False] * len(rule3_specs)
    for nt in cert["t3_terms"]:
        ri = int(nt["rule_idx"])
        lam = Fraction(int(nt["lam"][0]), int(nt["lam"][1]))
        delta = Fraction(int(nt["delta"][0]), int(nt["delta"][1]))
        kap = Fraction(int(nt["kap"][0]), int(nt["kap"][1]))
        ys = [Fraction(int(v), D2) for v in nt["y_int"]]
        assert len(ys) == 6 and all(v >= 0 for v in ys)
        cs = up_coeffs_exact(beta, delta, kap, lam, is_bip=bool(rule3_specs[ri]["is_bip"]))
        t3_active[ri] = True
        for ci in range(9):
            cval = cs[ci]
            if cval:
                for pw in range(6):
                    if ys[pw]: t3_agg[ri][ci][pw] += cval * ys[pw]

    t4_agg = [[Fraction(0)] * 9 for _ in range(len(rule4_specs))]
    t4_active = [False] * len(rule4_specs)
    for nt in cert["t4_terms"]:
        ki = int(nt["rule_idx"])
        lam = Fraction(int(nt["lam"][0]), int(nt["lam"][1]))
        delta = Fraction(int(nt["delta"][0]), int(nt["delta"][1]))
        kap = Fraction(int(nt["kap"][0]), int(nt["kap"][1]))
        y = Fraction(int(nt["y_int"]), D2)
        assert y >= 0
        cs = up_coeffs_exact(beta, delta, kap, lam, is_bip=bool(rule4_specs[ki]["is_bip"]))
        t4_active[ki] = True
        for ci in range(9):
            t4_agg[ki][ci] += y * cs[ci]

    print(f"  Active SOS blocks: {len(Q_blocks)} ({total_sos_sq} squares), rooted SOS squares: {total_rooted_sq}", flush=True)
    print(f"  Active rules: t3={[i for i, a in enumerate(t3_active) if a]}, t4={[rule4_specs[i]['name'] for i, a in enumerate(t4_active) if a]}", flush=True)

    L_frac = [Fraction(0)] * M

    # 1. Edge density term
    for h, A in enumerate(adjs8):
        ec = sum(A[i][j] for i in range(8) for j in range(8) if i != j)
        L_frac[h] += alpha_rho * (Fraction(ec, 56) - 8 * beta)

    # 2. Standard SOS blocks (t=0, 2, 4, 6) in pure Python int!
    if "t0_0" in Q_blocks:
        Q = Q_blocks["t0_0"]
        fk0, _ = gen_tf_flags(4, 0, [])
        fm0 = {k: i for i, k in enumerate(fk0)}
        pairs4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
        lut4 = [-1] * 64
        for m in range(64):
            A4 = mask_to_adj(4, m, pairs4)
            if not has_triangle(4, A4):
                lut4[m] = fm0[canon_flag(4, 0, A4)]
        combos84 = [(c, tuple(v for v in range(8) if v not in c)) for c in itertools.combinations(range(8), 4)]
        denom0 = len(combos84) * D2
        for h, A in enumerate(adjs8):
            acc = 0
            for a, b in combos84:
                m1 = A[a[0]][a[1]] | (A[a[0]][a[2]] << 1) | (A[a[0]][a[3]] << 2) | (A[a[1]][a[2]] << 3) | (A[a[1]][a[3]] << 4) | (A[a[2]][a[3]] << 5)
                m2 = A[b[0]][b[1]] | (A[b[0]][b[2]] << 1) | (A[b[0]][b[3]] << 2) | (A[b[1]][b[2]] << 3) | (A[b[1]][b[3]] << 4) | (A[b[2]][b[3]] << 5)
                acc += Q[lut4[m1]][lut4[m2]]
            L_frac[h] += Fraction(acc, denom0)

    t2_active = [ti for ti in range(2) if f"t2_{ti}" in Q_blocks]
    if t2_active:
        t2_luts = [None, None]
        for ti in t2_active:
            ta = all_g[2][1][ti]
            fk, _ = gen_tf_flags(5, 2, ta)
            fm = {k: i for i, k in enumerate(fk)}
            lut = [-1] * 512
            for m in range(512):
                A5 = [[0] * 5 for _ in range(5)]
                A5[0][1] = A5[1][0] = ta[0][1]
                for u in range(3):
                    if (m >> (2 * u)) & 1: A5[0][2 + u] = A5[2 + u][0] = 1
                    if (m >> (2 * u + 1)) & 1: A5[1][2 + u] = A5[2 + u][1] = 1
                if (m >> 6) & 1: A5[2][3] = A5[3][2] = 1
                if (m >> 7) & 1: A5[2][4] = A5[4][2] = 1
                if (m >> 8) & 1: A5[3][4] = A5[4][3] = 1
                if not has_triangle(5, A5):
                    lut[m] = fm[canon_flag(5, 2, A5)]
            t2_luts[ti] = lut
        combos63 = [(c, tuple(i for i in range(6) if i not in c)) for c in itertools.combinations(range(6), 3)]
        denom2 = 8 * 7 * len(combos63) * D2
        for h, A in enumerate(adjs8):
            acc = 0
            for x0 in range(8):
                Ax0 = A[x0]
                for x1 in range(8):
                    if x1 == x0: continue
                    ti = Ax0[x1]
                    lut = t2_luts[ti]
                    if lut is None: continue
                    Q = Q_blocks[f"t2_{ti}"]
                    Ax1 = A[x1]
                    rem = [v for v in range(8) if v != x0 and v != x1]
                    att = [Ax0[v] | (Ax1[v] << 1) for v in rem]
                    for (i0, i1, i2), (j0, j1, j2) in combos63:
                        a0, a1, a2 = rem[i0], rem[i1], rem[i2]
                        b0, b1, b2 = rem[j0], rem[j1], rem[j2]
                        mA = att[i0] | (att[i1] << 2) | (att[i2] << 4) | (A[a0][a1] << 6) | (A[a0][a2] << 7) | (A[a1][a2] << 8)
                        mB = att[j0] | (att[j1] << 2) | (att[j2] << 4) | (A[b0][b1] << 6) | (A[b0][b2] << 7) | (A[b1][b2] << 8)
                        acc += Q[lut[mA]][lut[mB]]
            L_frac[h] += Fraction(acc, denom2)

    t4_sos_active = [ti for ti in range(7) if f"t4_{ti}" in Q_blocks]
    if t4_sos_active:
        mask4_to_t4 = [-1] * 64
        t4_luts = [None] * 7
        for ti in t4_sos_active:
            ta = all_g[4][1][ti]
            m4 = ta[0][1] | (ta[0][2] << 1) | (ta[0][3] << 2) | (ta[1][2] << 3) | (ta[1][3] << 4) | (ta[2][3] << 5)
            mask4_to_t4[m4] = ti
            fk, _ = gen_tf_flags(6, 4, ta)
            fm = {k: i for i, k in enumerate(fk)}
            lut = [-1] * 512
            for m in range(512):
                A6 = [[0] * 6 for _ in range(6)]
                for a in range(4):
                    for b in range(4): A6[a][b] = ta[a][b]
                for a in range(4):
                    if (m >> a) & 1: A6[4][a] = A6[a][4] = 1
                    if (m >> (4 + a)) & 1: A6[5][a] = A6[a][5] = 1
                if (m >> 8) & 1: A6[4][5] = A6[5][4] = 1
                if not has_triangle(6, A6):
                    lut[m] = fm[canon_flag(6, 4, A6)]
            t4_luts[ti] = lut
        splits4 = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2), (1, 2, 0, 3), (1, 3, 0, 2), (2, 3, 0, 1))
        denom4 = 8 * 7 * 6 * 5 * 6 * D2
        for h, A in enumerate(adjs8):
            acc = 0
            for x0 in range(8):
                Ax0 = A[x0]
                for x1 in range(8):
                    if x1 == x0: continue
                    Ax1 = A[x1]; b0 = Ax0[x1]
                    for x2 in range(8):
                        if x2 == x0 or x2 == x1: continue
                        Ax2 = A[x2]; b1 = b0 | (Ax0[x2] << 1) | (Ax1[x2] << 3)
                        for x3 in range(8):
                            if x3 == x0 or x3 == x1 or x3 == x2: continue
                            m = b1 | (Ax0[x3] << 2) | (Ax1[x3] << 4) | (Ax2[x3] << 5)
                            ti = mask4_to_t4[m]
                            if ti < 0: continue
                            lut = t4_luts[ti]
                            Q = Q_blocks[f"t4_{ti}"]
                            Ax3 = A[x3]
                            rem = [v for v in range(8) if v != x0 and v != x1 and v != x2 and v != x3]
                            att = [Ax0[v] | (Ax1[v] << 1) | (Ax2[v] << 2) | (Ax3[v] << 3) for v in rem]
                            for i0, i1, j0, j1 in splits4:
                                mA = att[i0] | (att[i1] << 4) | (A[rem[i0]][rem[i1]] << 8)
                                mB = att[j0] | (att[j1] << 4) | (A[rem[j0]][rem[j1]] << 8)
                                acc += Q[lut[mA]][lut[mB]]
            L_frac[h] += Fraction(acc, denom4)

    t6_active = [ti for ti in range(38) if f"t6_{ti}" in Q_blocks]
    if t6_active:
        mask6_to_t6 = {}
        t6_p2i = {}
        for ti in t6_active:
            ta = all_g[6][1][ti]
            m = 0; bit = 0
            for a in range(6):
                for b in range(a + 1, 6):
                    if ta[a][b]: m |= 1 << bit
                    bit += 1
            mask6_to_t6[m] = ti
            p2i = [-1] * 64; cnt = 0
            for pat in range(64):
                ok = True
                for a in range(6):
                    if (pat >> a) & 1:
                        for b in range(a + 1, 6):
                            if ((pat >> b) & 1) and ta[a][b]:
                                ok = False; break
                        if not ok: break
                if ok:
                    p2i[pat] = cnt; cnt += 1
            t6_p2i[ti] = p2i
        denom6 = SCALE * D2
        for h, A in enumerate(adjs8):
            acc = 0
            for x0 in range(8):
                Ax0 = A[x0]
                for x1 in range(8):
                    if x1 == x0: continue
                    Ax1 = A[x1]; b0 = Ax0[x1]
                    for x2 in range(8):
                        if x2 == x0 or x2 == x1: continue
                        Ax2 = A[x2]; b1 = b0 | (Ax0[x2] << 1) | (Ax1[x2] << 5)
                        for x3 in range(8):
                            if x3 == x0 or x3 == x1 or x3 == x2: continue
                            Ax3 = A[x3]; b2 = b1 | (Ax0[x3] << 2) | (Ax1[x3] << 6) | (Ax2[x3] << 9)
                            for x4 in range(8):
                                if x4 in (x0, x1, x2, x3): continue
                                Ax4 = A[x4]; b3 = b2 | (Ax0[x4] << 3) | (Ax1[x4] << 7) | (Ax2[x4] << 10) | (Ax3[x4] << 12)
                                for x5 in range(8):
                                    if x5 in (x0, x1, x2, x3, x4): continue
                                    m = b3 | (Ax0[x5] << 4) | (Ax1[x5] << 8) | (Ax2[x5] << 11) | (Ax3[x5] << 13) | (Ax4[x5] << 14)
                                    ti = mask6_to_t6.get(m, -1)
                                    if ti < 0: continue
                                    used = (1 << x0) | (1 << x1) | (1 << x2) | (1 << x3) | (1 << x4) | (1 << x5)
                                    z1 = z2 = -1
                                    for v in range(8):
                                        if not ((used >> v) & 1):
                                            if z1 < 0: z1 = v
                                            else: z2 = v
                                    p2i = t6_p2i[ti]
                                    Az1, Az2 = A[z1], A[z2]
                                    f1 = p2i[Az1[x0] | (Az1[x1] << 1) | (Az1[x2] << 2) | (Az1[x3] << 3) | (Az1[x4] << 4) | (Az1[x5] << 5)]
                                    f2 = p2i[Az2[x0] | (Az2[x1] << 1) | (Az2[x2] << 2) | (Az2[x3] << 3) | (Az2[x4] << 4) | (Az2[x5] << 5)]
                                    Q = Q_blocks[f"t6_{ti}"]
                                    acc += Q[f1][f2] + Q[f2][f1]
            L_frac[h] += Fraction(acc, denom6)

    print("  [1/4] Standard SOS blocks (t=0,2,4,6) exact accumulation complete!", flush=True)

    # 3. Exact K1 fractional half in pure int (multiply by 4 * beta_den -> exact int!)
    k1_4_lut = [-1] * 64
    for m in range(64):
        p0, p1, p2 = (m >> 0) & 1, (m >> 1) & 1, (m >> 2) & 1
        e01, e02, e12 = (m >> 3) & 1, (m >> 4) & 1, (m >> 5) & 1
        if (e01 and p0 and p1) or (e02 and p0 and p2) or (e12 and p1 and p2) or (e01 and e02 and e12):
            continue
        A4 = [[0, p0, p1, p2], [p0, 0, e01, e02], [p1, e01, 0, e12], [p2, e02, e12, 0]]
        k1_4_lut[m] = fK1_4_map[canon_flag(4, 1, A4)]
    if any(v > 0 for v in k1_lin):
        k1_int = [int(v) for v in cert["k1_ex_lin_int"]]
        bn, bd = beta.numerator, beta.denominator
        denom_k1 = SCALE * D2 * 4 * bd
        combos52 = [(c, tuple(i for i in range(5) if i not in c)) for c in itertools.combinations(range(5), 2)]
        for h, A in enumerate(adjs8):
            acc = 0
            for x0 in range(8):
                Ax0 = A[x0]
                rem7 = [v for v in range(8) if v != x0]
                inA = [Ax0[v] for v in rem7]
                for i1 in range(7):
                    y1 = rem7[i1]; Ay1 = A[y1]; a1 = inA[i1]
                    for i2 in range(7):
                        if i2 == i1: continue
                        y2 = rem7[i2]; is_e = Ay1[y2]; a2 = inA[i2]
                        is_AD = is_e and (a1 + a2 == 1)
                        is_D = is_e and (a1 == 0 and a2 == 0)
                        r5 = [rem7[k] for k in range(7) if k != i1 and k != i2]
                        r5a = [inA[k] for k in range(7) if k != i1 and k != i2]
                        for (z0, z1), (w0, w1, w2) in combos52:
                            az0, az1 = r5a[z0], r5a[z1]
                            v0, v1, v2 = r5[w0], r5[w1], r5[w2]
                            p0, p1, p2 = r5a[w0], r5a[w1], r5a[w2]
                            fi = k1_4_lut[p0 | (p1 << 1) | (p2 << 2) | (A[v0][v1] << 3) | (A[v0][v2] << 4) | (A[v1][v2] << 5)]
                            w_fi = k1_int[fi]
                            if not w_fi: continue
                            # Multiplied by 4*bd:
                            # -24*beta -> -96*bn
                            # 6*((1-az0)*(1/2-az1)+(1-az1)*(1/2-az0)) -> 12*bd*((1-az0)*(1-2*az1)+(1-az1)*(1-2*az0))
                            # 12*(1/2-az0)*(1/2-az1) -> 12*bd*(1-2*az0)*(1-2*az1)
                            val = (-96 * bn) if (az0 == 0 and az1 == 0) else 0
                            if is_AD:
                                val += 12 * bd * ((1 - az0) * (1 - 2 * az1) + (1 - az1) * (1 - 2 * az0))
                            elif is_D:
                                val += 12 * bd * (1 - 2 * az0) * (1 - 2 * az1)
                            if val:
                                acc += w_fi * val
            L_frac[h] += Fraction(acc, denom_k1)

    # 4. ALL 2-seed K2 and E2 constraints in pure Python int!
    e2_4_lut = {}
    for p1 in range(4):
        for p2 in range(4):
            for e12 in (0, 1):
                if e12 and (((p1 & 1) and (p2 & 1)) or ((p1 >> 1) and (p2 >> 1))): continue
                a = [[0, 0, p1 & 1, p2 & 1], [0, 0, p1 >> 1, p2 >> 1],
                     [p1 & 1, p1 >> 1, 0, e12], [p2 & 1, p2 >> 1, e12, 0]]
                e2_4_lut[(p1, p2, e12)] = fE2_4_map[canon_flag(4, 2, a)]
    k2_4_lut = {}
    for p1 in (0, 1, 2):
        for p2 in (0, 1, 2):
            for e12 in (0, 1):
                if e12 and ((p1 == 1 and p2 == 1) or (p1 == 2 and p2 == 2)): continue
                a = [[0, 1, 1 if p1 == 1 else 0, 1 if p2 == 1 else 0],
                     [1, 0, 1 if p1 == 2 else 0, 1 if p2 == 2 else 0],
                     [1 if p1 == 1 else 0, 1 if p1 == 2 else 0, 0, e12],
                     [1 if p2 == 1 else 0, 1 if p2 == 2 else 0, e12, 0]]
                k2_4_lut[(p1, p2, e12)] = fK2_4_map[canon_flag(4, 2, a)]

    # Clear denominators for E2-UP-lin, E2-UP-SOS, E2-Quartic to a single exact LCM integer G_e2!
    denoms_e2 = [4 * beta.denominator, D2]
    collect_denoms(e2_lin_agg, denoms_e2)
    collect_denoms(e2_sos_sym, denoms_e2)
    collect_denoms(e2q_agg, denoms_e2)
    G_e2 = lcm(*denoms_e2)
    e2l = scale_nested_to_int(e2_lin_agg, G_e2)
    e2s = scale_nested_to_int(e2_sos_sym, G_e2)
    q_1, q_s2, q_s4, q_rho, q_s2rho, q_s4rho, q_rU, q_rD, q_srDmU, q_srho = scale_nested_to_int(e2q_agg, G_e2)
    has_e2q = any(c != 0 for c in e2q_agg)

    bn, bd = beta.numerator, beta.denominator
    v6_int = [int(v) for v in cert["ne_v6_lin_int"]]
    Qsh_sym = [[Q_sh[i][j] + Q_sh[j][i] for j in range(3)] for i in range(3)]
    Qv6s_sym = [[Q_v6s[i][j] + Q_v6s[j][i] for j in range(4)] for i in range(4)]

    splits4 = ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2), (1, 2, 0, 3), (1, 3, 0, 2), (2, 3, 0, 1))
    denom_k2v = SCALE * D2 * 4 * bd
    denom_e2_int = SCALE * G_e2

    for h, A in enumerate(adjs8):
        acc_k2v = 0   # scaled by 4 * bd * D2
        acc_e2 = 0    # scaled by G_e2
        for x1 in range(8):
            Ax1 = A[x1]
            for x2 in range(8):
                if x2 == x1: continue
                Ax2 = A[x2]
                rem6 = [v for v in range(8) if v != x1 and v != x2]
                if Ax1[x2]:
                    pats = [Ax1[v] + 2 * Ax2[v] for v in rem6]
                    for i1 in range(6):
                        y1 = rem6[i1]; Ay1 = A[y1]; p_y1 = pats[i1]
                        for i2 in range(6):
                            if i2 == i1: continue
                            y2 = rem6[i2]; is_e = Ay1[y2]
                            ok_e = is_e and not ((p_y1 == 1 and pats[i2] == 2) or (p_y1 == 2 and pats[i2] == 1))
                            r4 = [rem6[k] for k in range(6) if k != i1 and k != i2]
                            r4p = [pats[k] for k in range(6) if k != i1 and k != i2]
                            for a0, a1, b0, b1 in splits4:
                                fA = k2_4_lut[(r4p[a0], r4p[a1], A[r4[a0]][r4[a1]])]
                                fB = k2_4_lut[(r4p[b0], r4p[b1], A[r4[b0]][r4[b1]])]
                                qk = Q_k2[fA][fB]
                                if qk:
                                    # (4*(1/4 if ok_e else 0) - 8*beta) * 4*bd = (4*bd if ok_e else 0) - 32*bn
                                    acc_k2v += qk * ((4 * bd if ok_e else 0) - 32 * bn)
                                pw1, pw2 = r4p[a0], r4p[a1]
                                pz1, pz2 = r4p[b0], r4p[b1]
                                qs = Qsh_sym[pw1][pw2]
                                if qs:
                                    val_sh = (-16 * bn) if (pz1 == 0 and pz2 == 0) else 0
                                    if ok_e:
                                        # 4*(e1_1*e2_2 + e1_2*e2_1) = (1-2*I(pz1==1))*(1-2*I(pz2==2)) + ...
                                        val_sh += bd * (
                                            (1 - (2 if pz1 == 1 else 0)) * (1 - (2 if pz2 == 2 else 0))
                                            + (1 - (2 if pz2 == 1 else 0)) * (1 - (2 if pz1 == 2 else 0))
                                        )
                                    if val_sh:
                                        acc_k2v += qs * val_sh
                else:
                    pats = [Ax1[v] + 2 * Ax2[v] for v in rem6]
                    inU = [1 if p > 0 else 0 for p in pats]
                    sval = [1 - 2 * u for u in inU]
                    for i1 in range(6):
                        y1 = rem6[i1]; Ay1 = A[y1]; u1 = inU[i1]
                        for i2 in range(6):
                            if i2 == i1: continue
                            y2 = rem6[i2]; is_e = Ay1[y2]; u2 = inU[i2]
                            both_U = is_e and (u1 == 1 and u2 == 1)
                            both_D = is_e and (u1 == 0 and u2 == 0)
                            r4 = [rem6[k] for k in range(6) if k != i1 and k != i2]
                            r4p = [pats[k] for k in range(6) if k != i1 and k != i2]
                            r4s = [sval[k] for k in range(6) if k != i1 and k != i2]

                            if has_e2q:
                                z_s_sum = r4s[0] + r4s[1] + r4s[2] + r4s[3]
                                z_s2_sum = (r4s[0]*r4s[1] + r4s[0]*r4s[2] + r4s[0]*r4s[3]
                                          + r4s[1]*r4s[2] + r4s[1]*r4s[3] + r4s[2]*r4s[3])
                                z_s4_24 = 24 * r4s[0] * r4s[1] * r4s[2] * r4s[3]
                                acc_e2 += 24 * q_1 + 4 * z_s2_sum * q_s2 + z_s4_24 * q_s4
                                if is_e:
                                    acc_e2 += 24 * q_rho + 4 * z_s2_sum * q_s2rho + z_s4_24 * q_s4rho + 6 * z_s_sum * q_srho
                                    if both_U:
                                        acc_e2 += 24 * q_rU - 6 * z_s_sum * q_srDmU
                                    elif both_D:
                                        acc_e2 += 24 * q_rD + 6 * z_s_sum * q_srDmU

                            for a0, a1, b0, b1 in splits4:
                                fA = e2_4_lut[(r4p[a0], r4p[a1], A[r4[a0]][r4[a1]])]
                                fB = e2_4_lut[(r4p[b0], r4p[b1], A[r4[b0]][r4[b1]])]
                                pw1, pw2 = r4p[a0], r4p[a1]
                                pz1, pz2 = r4p[b0], r4p[b1]
                                s1, s2 = r4s[b0], r4s[b1]
                                s_sum = s1 + s2
                                ss = s1 * s2

                                qv4 = Q_v4[fA][fB]
                                if qv4:
                                    acc_k2v += qv4 * ((4 * bd if (is_e and not both_U) else 0) - 32 * bn)

                                wv6l = v6_int[fA]
                                qv6s = Qv6s_sym[pw1][pw2]
                                if wv6l or qv6s:
                                    val_v6 = (-16 * bn) if (pz1 == 0 and pz2 == 0) else 0
                                    if is_e and not both_U:
                                        val_v6 += bd * (
                                            (1 - (2 if pz1 in (1, 3) else 0)) * (1 - (2 if pz2 == 2 else 0))
                                            + (1 - (2 if pz2 in (1, 3) else 0)) * (1 - (2 if pz1 == 2 else 0))
                                        )
                                    if val_v6:
                                        if wv6l: acc_k2v += 2 * wv6l * val_v6
                                        if qv6s: acc_k2v += qv6s * val_v6

                                # E2-UP-lin & E2-UP-SOS in pure int!
                                acc_e2 += 4 * e2l[3][fA] + 2 * s_sum * e2l[4][fA] + 4 * ss * e2l[5][fA]
                                acc_e2 += 2 * e2s[3][pw1][pw2] + s_sum * e2s[4][pw1][pw2] + 2 * ss * e2s[5][pw1][pw2]
                                if is_e:
                                    acc_e2 += 4 * e2l[2][fA] + 4 * ss * e2l[7][fA] + 2 * s_sum * e2l[8][fA]
                                    acc_e2 += 2 * e2s[2][pw1][pw2] + 2 * ss * e2s[7][pw1][pw2] + s_sum * e2s[8][pw1][pw2]
                                    if both_U:
                                        acc_e2 += 4 * e2l[0][fA] - 2 * s_sum * e2l[6][fA]
                                        acc_e2 += 2 * e2s[0][pw1][pw2] - s_sum * e2s[6][pw1][pw2]
                                    elif both_D:
                                        acc_e2 += 4 * e2l[1][fA] + 2 * s_sum * e2l[6][fA]
                                        acc_e2 += 2 * e2s[1][pw1][pw2] + s_sum * e2s[6][pw1][pw2]
        L_frac[h] += Fraction(acc_k2v, denom_k2v) + Fraction(acc_e2, denom_e2_int)

    print("  [2/4] All 1-seed (K1) and 2-seed (K2, E2, Quartic) exact int accumulation complete!", flush=True)

    # 5. 3-seed t3_1 in pure int!
    active_r3 = [ri for ri, act in enumerate(t3_active) if act]
    if active_r3:
        denoms_3 = [1]
        collect_denoms(t3_agg, denoms_3)
        G_3 = lcm(*denoms_3)
        t3i = scale_nested_to_int(t3_agg, G_3)
        denom_3 = SCALE * G_3
        ta = all_g[3][1][1]
        ta_mask = ta[0][1] | (ta[0][2] << 1) | (ta[1][2] << 2)
        inU3 = [[1 if p in rule3_specs[ri]["pats"] else 0 for p in range(8)] for ri in range(len(rule3_specs))]
        s3 = [[1 - 2 * u for u in row] for row in inU3]
        triples = []
        for i1 in range(5):
            for i2 in range(5):
                if i2 == i1: continue
                r3 = [k for k in range(5) if k != i1 and k != i2]
                for wi in range(3):
                    w = r3[wi]
                    zs = [r3[k] for k in range(3) if k != wi]
                    triples.append((i1, i2, w, zs[0], zs[1]))
        for h, A in enumerate(adjs8):
            acc = 0
            for tup in itertools.permutations(range(8), 3):
                if (A[tup[0]][tup[1]] | (A[tup[0]][tup[2]] << 1) | (A[tup[1]][tup[2]] << 2)) != ta_mask:
                    continue
                rem = [v for v in range(8) if v not in tup]
                pats = [A[v][tup[0]] | (A[v][tup[1]] << 1) | (A[v][tup[2]] << 2) for v in rem]
                for i1, i2, w, j0, j1 in triples:
                    is_e = A[rem[i1]][rem[i2]]
                    pw = pats[w]
                    p_y1, p_y2, p_z0, p_z1 = pats[i1], pats[i2], pats[j0], pats[j1]
                    for ri in active_r3:
                        u_row = inU3[ri]; s_row = s3[ri]; agg = t3i[ri]
                        ssum = s_row[p_z0] + s_row[p_z1]
                        s2_2 = 2 * s_row[p_z0] * s_row[p_z1]
                        acc += 2 * agg[3][pw] + ssum * agg[4][pw] + s2_2 * agg[5][pw]
                        if is_e:
                            acc += 2 * agg[2][pw] + s2_2 * agg[7][pw] + ssum * agg[8][pw]
                            u1, u2 = u_row[p_y1], u_row[p_y2]
                            if u1 and u2:
                                acc += 2 * agg[0][pw] - ssum * agg[6][pw]
                            elif (not u1) and (not u2):
                                acc += 2 * agg[1][pw] + ssum * agg[6][pw]
            L_frac[h] += Fraction(acc, denom_3)

    print("  [3/4] 3-seed t3_1 exact int accumulation complete!", flush=True)

    # 6. 4-seed (active UP rules + 2K2 9x9 Vise SOS + BOTH orthogonal 2K2 Vises) in pure int!
    denoms_4 = [1]
    collect_denoms(t4_agg, denoms_4)
    G_4 = lcm(*denoms_4)
    t4i = scale_nested_to_int(t4_agg, G_4)
    denom_4 = SCALE * G_4

    Qv9_sym = [[Q_v9[i][j] + Q_v9[j][i] for j in range(9)] for i in range(9)]
    has_v9 = any(Q_v9[i][j] != 0 for i in range(9) for j in range(9))
    v8a_int = int(cert["v8_2k2_a_int"])
    v8b_int = int(cert["v8_2k2_b_int"])
    has_2k2_vise = has_v9 or (v8a_int > 0) or (v8b_int > 0)
    vp_2k2 = [0, 1, 2, 3, 4, 5, 8, 10, 12]
    p2i_2k2 = {p: i for i, p in enumerate(vp_2k2)}
    crown_set = {3, 5, 10, 12}

    by_ti = {}
    for ki, act in enumerate(t4_active):
        if act:
            by_ti.setdefault(int(rule4_specs[ki]["ti"]), []).append(ki)
    if has_2k2_vise:
        by_ti.setdefault(1, [])

    inU4 = [[1 if p in rule4_specs[ki]["pats"] else 0 for p in range(16)] for ki in range(len(rule4_specs))]
    s4 = [[1 - 2 * u for u in row] for row in inU4]
    pair_to_z = []
    for i1 in range(4):
        for i2 in range(4):
            if i2 == i1: continue
            r2 = [k for k in range(4) if k != i1 and k != i2]
            pair_to_z.append((i1, i2, r2[0], r2[1]))

    for ti, kis in by_ti.items():
        ta = all_g[4][1][ti]
        ta_mask = 0; bit = 0
        for a in range(4):
            for b in range(a + 1, 4):
                if ta[a][b]: ta_mask |= 1 << bit
                bit += 1
        do_vise = (ti == 1 and has_2k2_vise)
        for h, A in enumerate(adjs8):
            acc_up = 0
            acc_v = 0
            for tup in itertools.permutations(range(8), 4):
                ok = True; bit = 0
                for a in range(4):
                    Aa = A[tup[a]]
                    for b in range(a + 1, 4):
                        if Aa[tup[b]] != ((ta_mask >> bit) & 1):
                            ok = False; break
                        bit += 1
                    if not ok: break
                if not ok: continue
                rem = [v for v in range(8) if v not in tup]
                pats = [A[v][tup[0]] | (A[v][tup[1]] << 1) | (A[v][tup[2]] << 2) | (A[v][tup[3]] << 3) for v in rem]
                for i1, i2, j0, j1 in pair_to_z:
                    is_e = A[rem[i1]][rem[i2]]
                    py1, py2, pz0, pz1 = pats[i1], pats[i2], pats[j0], pats[j1]
                    for ki in kis:
                        u_row = inU4[ki]; s_row = s4[ki]; agg = t4i[ki]
                        ssum = s_row[pz0] + s_row[pz1]
                        s2_2 = 2 * s_row[pz0] * s_row[pz1]
                        acc_up += 2 * agg[3] + ssum * agg[4] + s2_2 * agg[5]
                        if is_e:
                            acc_up += 2 * agg[2] + s2_2 * agg[7] + ssum * agg[8]
                            u1, u2 = u_row[py1], u_row[py2]
                            if u1 and u2:
                                acc_up += 2 * agg[0] - ssum * agg[6]
                            elif (not u1) and (not u2):
                                acc_up += 2 * agg[1] + ssum * agg[6]
                    if do_vise:
                        bothU = (py1 in crown_set) and (py2 in crown_set)
                        if has_v9:
                            qv = Qv9_sym[p2i_2k2[pz0]][p2i_2k2[pz1]]
                            if qv:
                                # ((1/4 if ok else 0) - 2*beta) * 4*bd = (bd if ok else 0) - 8*bn
                                acc_v += qv * ((bd if (is_e and not bothU) else 0) - 8 * bn)
                        if v8a_int:
                            va = (-16 * bn) if ((pz0 not in crown_set) and (pz1 not in crown_set)) else 0
                            if is_e and not bothU:
                                va += bd * (
                                    (1 - (2 if pz0 in (3, 5) else 0)) * (1 - (2 if pz1 in (10, 12) else 0))
                                    + (1 - (2 if pz1 in (3, 5) else 0)) * (1 - (2 if pz0 in (10, 12) else 0))
                                )
                            if va: acc_v += v8a_int * va
                        if v8b_int:
                            vb = (-16 * bn) if ((pz0 not in crown_set) and (pz1 not in crown_set)) else 0
                            if is_e and not bothU:
                                vb += bd * (
                                    (1 - (2 if pz0 in (3, 10) else 0)) * (1 - (2 if pz1 in (5, 12) else 0))
                                    + (1 - (2 if pz1 in (3, 10) else 0)) * (1 - (2 if pz0 in (5, 12) else 0))
                                )
                            if vb: acc_v += v8b_int * vb
            L_frac[h] += Fraction(acc_up, denom_4) + Fraction(acc_v, denom_k2v)

    print("  [4/4] 4-seed (incl. 2K2 Crown Jewel 9x9 Vise SOS & orthogonal Vises) exact int accumulation complete!", flush=True)

    elapsed_ms = (time.monotonic_ns() - t_start) // 1000000
    max_L = max(L_frac)
    min_L = min(L_frac)
    worst_h = L_frac.index(max_L)
    neg_count = sum(1 for x in L_frac if x < 0)
    print(f"\n=== EXACT ZERO-FLOAT VERIFICATION RESULT (N=8, M={M} graphs, {elapsed_ms} ms) ===", flush=True)
    print(f"  Strictly negative graphs: {neg_count}/{M}", flush=True)
    print(f"  max_H L(H) = {frac_dec(max_L, 12)}  (worst graph h={worst_h})", flush=True)
    print(f"  Exact margin eps = -max_H L(H) ~ {frac_dec(-max_L, 12)}", flush=True)
    print(f"  min_H L(H) = {frac_dec(min_L, 12)}", flush=True)
    assert neg_count == M and max_L < 0, f"FAILED! max_L = {max_L}"
    print(f"  VERIFIED 100% ZERO-FLOAT: beta(G) <= {beta} = {frac_dec(beta, 6)} (< 1/40) FOR ALL TRIANGLE-FREE GRAPHS G!", flush=True)
    if return_L:
        return L_frac, cert, all_g
    return True


if __name__ == "__main__":
    ast_audit_self()
    default_cert = os.path.join(
        os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
        "certificates",
        "erdos128_n8_31_1250.json",
    )
    cert_path = sys.argv[1] if len(sys.argv) > 1 else default_cert
    verify_n8(cert_path)
