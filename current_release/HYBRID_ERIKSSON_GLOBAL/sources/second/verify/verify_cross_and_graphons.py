"""
Independent Cross-Verifier, Extremal Graphon Soundness Suite, and Bit-for-Bit Unlabeling
Identity Audit for Erdos Problem #128 (beta(G) <= 31/1250 = 248/10000 = 0.0248 < 1/40).

Verifies:
  1. OEIS A006785(1..8) = [1, 2, 3, 7, 14, 38, 107, 410] + networkx Graph Atlas 1-to-1 match at N=7
     + VF2 pairwise non-isomorphism of all 410 triangle-free graphs on N=8!
  2. Exact Fraction soundness (nonnegativity >= 0) of EVERY individual constraint family
     (Edge density, Exact K1, K2-SOS, shE-SOS, neV4-SOS, neV6-lin/SOS, E2 Mantel-Bipartite UP,
      E2 Ramanujan Quartic, 3-seed t3_1 UP, ALL 11 4-seed UP rules, 2K2 9x9 Vise SOS, and
      BOTH orthogonal 2K2 degree-8 Vises) directly on the exact graphons of:
       - C5 (true beta = 1/50 = 0.0200),
       - Petersen (true beta = 1/50 = 0.0200),
       - Clebsch (true beta = 1/64 = 0.015625)!
  3. BIT-FOR-BIT EXACT Fraction UNLABELING IDENTITY AUDIT:
       sum_{H in TF_8} p(H, W) * L_per_graph(H) == L_direct_graphon(W)
     on BOTH C5 (5v) and a truly asymmetric 7-vertex triangle-free graph Asym_7v (|Aut| = 1,
     containing all 7 triangle-free 4-vertex induced subgraphs I4, 2K2, C4, K2+2K1, P4, P3+K1,
     K1,3 and exercising 41/48 SOS blocks plus all 12 constraint families simultaneously!),
     ruling out any sign, factor, or normalization bug anywhere in verify_zero_float.py!
"""

import itertools
import os
import sys
from fractions import Fraction

import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_zero_float import (
    verify_n8,
    canon_graph,
    canon_flag,
    gen_tf_flags,
    gram_int,
    up_coeffs_exact,
    frac_dec,
    has_triangle,
)


def make_c5():
    A = [[0] * 5 for _ in range(5)]
    for i in range(5):
        A[i][(i + 1) % 5] = A[(i + 1) % 5][i] = 1
    return A


def make_petersen():
    subs = [3, 5, 6, 9, 10, 12, 17, 18, 20, 24]
    return [[1 if (subs[i] & subs[j]) == 0 else 0 for j in range(10)] for i in range(10)]


def make_clebsch():
    gens = {1, 2, 4, 8, 15}
    return [[1 if (i ^ j) in gens else 0 for j in range(16)] for i in range(16)]


def make_asym7():
    """
    Truly asymmetric (|Aut| = 1) 7-vertex triangle-free graph containing all 7
    triangle-free 4-vertex induced subgraphs (I4, 2K2, C4, K2+2K1, P4, P3+K1, K1,3).
    Its blow-up has C(7+8-1, 8) = 3003 multisets of size 8 and exercises 41/48 SOS blocks
    alongside all 12 constraint families simultaneously.
    """
    A = [[0] * 7 for _ in range(7)]
    for u, v in [(0, 2), (1, 5), (2, 6), (3, 4), (3, 6), (4, 5), (5, 6)]:
        A[u][v] = A[v][u] = 1
    assert not has_triangle(7, A)
    G = nx.Graph()
    G.add_nodes_from(range(7))
    for i in range(7):
        for j in range(i + 1, 7):
            if A[i][j]:
                G.add_edge(i, j)
    assert len(list(GraphMatcher(G, G).isomorphisms_iter())) == 1, "Asym_7v must have |Aut| = 1"
    return A


def exact_blowup_p8(A, keys8):
    """Exact Fraction N=8 induced subgraph densities p(H, W) of blowup of graph A using multinomial multisets!"""
    n = len(A)
    kmap = {k: i for i, k in enumerate(keys8)}
    counts = [0] * len(keys8)
    fact8 = 40320
    fact = [1, 1, 2, 6, 24, 120, 720, 5040, 40320]
    for comb_tup in itertools.combinations_with_replacement(range(n), 8):
        # Multinomial multiplicity = 8! / prod(c_i!)
        mult = fact8
        prev = -1
        run = 0
        for x in comb_tup:
            if x == prev:
                run += 1
            else:
                if run > 1:
                    mult //= fact[run]
                prev = x
                run = 1
        if run > 1:
            mult //= fact[run]
        sub = [[A[comb_tup[i]][comb_tup[j]] if i != j else 0 for j in range(8)] for i in range(8)]
        counts[kmap[canon_graph(8, sub)]] += mult
    total = n ** 8
    assert sum(counts) == total
    return [Fraction(c, total) for c in counts]


def direct_graphon_L(A, cert, all_g, beta_override=None, check_soundness=False):
    """
    Directly evaluate EVERY term of L(W) on the blowup graphon W of finite graph A in exact Fraction
    (NO N=8 subgraph unlabeling — pure graphon integrals over n^t seed tuples!).
    When check_soundness=True, asserts every individual constraint family is >= 0 at beta_override!
    """
    n = len(A)
    D = int(cert["denom"])
    D2 = D * D
    beta = beta_override if beta_override is not None else Fraction(int(cert["beta_num"]), int(cert["beta_den"]))
    n2 = n * n
    rho = Fraction(sum(A[i][j] for i in range(n) for j in range(n)), n2)

    total_L = Fraction(0)

    # 1. Edge density term: alpha_rho * (rho - 8*beta)
    val_rho = rho - 8 * beta
    if check_soundness:
        assert val_rho >= 0, f"rho - 8*beta = {val_rho} < 0"
    total_L += Fraction(int(cert["alpha_rho_int"]), D2) * val_rho

    # 2. Standard SOS blocks (t=0, 2, 4, 6): E_x [ f(x)^T Q f(x) ] >= 0!
    if not check_soundness:
        for sb in cert["sos_blocks"]:
            lbl = sb["label"]
            nf = int(sb["nf"])
            Q = gram_int(sb["V_int"], nf)
            t = int(lbl.split("_")[0][1:])
            ti = int(lbl.split("_")[1])
            ell = (8 + t) // 2
            m_rem = ell - t
            if t == 0:
                fk, _ = gen_tf_flags(4, 0, [])
                fm = {k: i for i, k in enumerate(fk)}
                fvec = [Fraction(0)] * nf
                for tup in itertools.product(range(n), repeat=4):
                    sub = [[A[tup[i]][tup[j]] if i != j else 0 for j in range(4)] for i in range(4)]
                    fvec[fm[canon_flag(4, 0, sub)]] += 1
                fvec = [x / (n ** 4) for x in fvec]
                qval = sum(fvec[i] * fvec[j] * Q[i][j] for i in range(nf) for j in range(nf))
                total_L += qval / D2
            else:
                ta = all_g[t][1][ti]
                ta_mask = 0; bit = 0
                for a in range(t):
                    for b in range(a + 1, t):
                        if ta[a][b]: ta_mask |= 1 << bit
                        bit += 1
                fk, _ = gen_tf_flags(ell, t, ta)
                fm = {k: i for i, k in enumerate(fk)}
                # Precompute valid flag LUT
                acc = Fraction(0)
                for tup in itertools.product(range(n), repeat=t):
                    ok = True; bit = 0
                    for a in range(t):
                        for b in range(a + 1, t):
                            if A[tup[a]][tup[b]] != ((ta_mask >> bit) & 1):
                                ok = False; break
                            bit += 1
                        if not ok: break
                    if not ok: continue
                    # Compute flag density vector fvec of length nf over n^{m_rem} tuples!
                    fvec = [0] * nf
                    for rem in itertools.product(range(n), repeat=m_rem):
                        verts = tup + rem
                        sub = [[A[verts[i]][verts[j]] if i != j else 0 for j in range(ell)] for i in range(ell)]
                        fvec[fm[canon_flag(ell, t, sub)]] += 1
                    qval = sum(fvec[i] * fvec[j] * Q[i][j] for i in range(nf) for j in range(nf) if fvec[i] and fvec[j])
                    acc += Fraction(qval, n ** (2 * m_rem))
                total_L += acc / (D2 * (n ** t))

    # 3. Exact K1 fractional half (deg 5 x 12 size-4 K1-flags)
    fK1_4_keys, _ = gen_tf_flags(4, 1, [[0]])
    fK1_4_map = {k: i for i, k in enumerate(fK1_4_keys)}
    k1_lin = [Fraction(int(v), D2) for v in cert["k1_ex_lin_int"]]
    for x0 in range(n):
        inA = [A[x0][v] for v in range(n)]
        a = Fraction(sum(inA), n)
        d_sz = 1 - a
        rAD2 = Fraction(sum(A[u][v] for u in range(n) for v in range(n) if inA[u] + inA[v] == 1), n2)
        rD = Fraction(sum(A[u][v] for u in range(n) for v in range(n) if inA[u] == 0 and inA[v] == 0), n2)
        slack = d_sz * (Fraction(1, 2) - a) * rAD2 + (Fraction(1, 2) - a) ** 2 * rD - 2 * d_sz * d_sz * beta
        if check_soundness:
            assert slack >= 0, f"Exact K1 violated at x0={x0}: {slack}"
        elif any(v > 0 for v in k1_lin):
            fvec = [0] * 12
            for w0, w1, w2 in itertools.product(range(n), repeat=3):
                verts = (x0, w0, w1, w2)
                sub = [[A[verts[i]][verts[j]] if i != j else 0 for j in range(4)] for i in range(4)]
                fvec[fK1_4_map[canon_flag(4, 1, sub)]] += 1
            wt_k1 = sum(k1_lin[fi] * Fraction(fvec[fi], n ** 3) for fi in range(12))
            total_L += wt_k1 * slack / n

    # 4. 2-seed K2 and E2 constraints
    fK2_4_keys, _ = gen_tf_flags(4, 2, [[0, 1], [1, 0]])
    fK2_4_map = {k: i for i, k in enumerate(fK2_4_keys)}
    fE2_4_keys, _ = gen_tf_flags(4, 2, [[0, 0], [0, 0]])
    fE2_4_map = {k: i for i, k in enumerate(fE2_4_keys)}

    Q_k2 = gram_int(cert["k2_sos_V_int"], 10) if cert["k2_sos_V_int"] else [[0]*10 for _ in range(10)]
    Q_sh = gram_int(cert["she_sos_V_int"], 3) if cert["she_sos_V_int"] else [[0]*3 for _ in range(3)]
    Q_v4 = gram_int(cert["ne_v4_sos_V_int"], 15) if cert["ne_v4_sos_V_int"] else [[0]*15 for _ in range(15)]
    Q_v6s = gram_int(cert["ne_v6_sos_V_int"], 4) if cert["ne_v6_sos_V_int"] else [[0]*4 for _ in range(4)]
    v6_lin = [Fraction(int(v), D2) for v in cert["ne_v6_lin_int"]]

    for x1 in range(n):
        for x2 in range(n):
            pats = [A[x1][v] + 2 * A[x2][v] for v in range(n)]
            if A[x1][x2]:
                # K2
                a = Fraction(sum(1 for p in pats if p == 1), n)
                b = Fraction(sum(1 for p in pats if p == 2), n)
                d_sz = Fraction(sum(1 for p in pats if p == 0), n)
                rAB2 = Fraction(sum(A[u][v] for u in range(n) for v in range(n) if (pats[u] == 1 and pats[v] == 2) or (pats[u] == 2 and pats[v] == 1)), n2)
                s_k2 = Fraction(1, 4) * (rho - rAB2) - 2 * beta
                s_sh = (Fraction(1, 2) - a) * (Fraction(1, 2) - b) * (rho - rAB2) - 2 * d_sz * d_sz * beta
                if check_soundness:
                    assert s_k2 >= 0 and s_sh >= 0, f"K2 violated: {s_k2}, {s_sh}"
                else:
                    fvec10 = [0] * 10
                    fvec3 = [Fraction(sum(1 for p in pats if p == c), n) for c in range(3)]
                    for w0, w1 in itertools.product(range(n), repeat=2):
                        verts = (x1, x2, w0, w1)
                        sub = [[A[verts[i]][verts[j]] if i != j else 0 for j in range(4)] for i in range(4)]
                        fvec10[fK2_4_map[canon_flag(4, 2, sub)]] += 1
                    w_k2 = sum(Fraction(fvec10[i], n2) * Fraction(fvec10[j], n2) * Fraction(Q_k2[i][j], D2) for i in range(10) for j in range(10) if fvec10[i] and fvec10[j])
                    w_sh = sum(fvec3[i] * fvec3[j] * Fraction(Q_sh[i][j], D2) for i in range(3) for j in range(3))
                    total_L += (w_k2 * s_k2 + w_sh * s_sh) / n2
            else:
                # E2
                u_ind = [1 if p > 0 else 0 for p in pats]
                u = Fraction(sum(u_ind), n)
                s = 1 - 2 * u
                rU = Fraction(sum(A[i][j] for i in range(n) for j in range(n) if u_ind[i] and u_ind[j]), n2)
                rD = Fraction(sum(A[i][j] for i in range(n) for j in range(n) if (not u_ind[i]) and (not u_ind[j])), n2)
                e1 = Fraction(sum(1 for p in pats if p in (1, 3)), n)
                b_e2 = Fraction(sum(1 for p in pats if p == 2), n)
                d_sz = 1 - u
                s_v4 = Fraction(1, 4) * (rho - rU) - 2 * beta
                s_v6 = (Fraction(1, 2) - e1) * (Fraction(1, 2) - b_e2) * (rho - rU) - 2 * d_sz * d_sz * beta
                if check_soundness:
                    assert s_v4 >= 0 and s_v6 >= 0, f"E2 Vise violated: {s_v4}, {s_v6}"
                    for lam in (Fraction(1, 20), Fraction(1, 5), Fraction(1, 2)):
                        for delta, kap in ((Fraction(0), Fraction(0)), (Fraction(0), Fraction(1, 2)), (Fraction(1, 2), Fraction(0)), (Fraction(-1, 2), Fraction(0))):
                            cs = up_coeffs_exact(beta, delta, kap, lam, is_bip=True)
                            val_up = cs[0]*rU + cs[1]*rD + cs[2]*rho + cs[3] + cs[4]*s + cs[5]*s*s + cs[6]*s*(rD-rU) + cs[7]*s*s*rho + cs[8]*s*rho
                            assert val_up >= 0, f"E2 Mantel-Bip UP violated: {val_up}"
                    for t in (Fraction(1, 25), Fraction(7, 50), Fraction(7, 20)):
                        q0 = t * (1 + 2 * t) / (2 * (1 + t) * (1 + t))
                        q2 = (1 + 2 * t + 3 * t * t) / (2 * t * (1 + t) * (1 + t))
                        q4 = Fraction(-1) / (2 * t * (1 + t) * (1 + t))
                        env_q = (Fraction(1, 2)*rho - 4*beta) * (q0 + q2*s*s + q4*(s**4))
                        for delta, kap in ((Fraction(0), Fraction(0)), (Fraction(0), Fraction(1, 2)), (Fraction(1, 2), Fraction(0)), (Fraction(-1, 2), Fraction(0))):
                            alpha = Fraction(1, 2) + delta
                            val_q = alpha*rD + (1-alpha)*rU + kap*s*(rD-rU) - kap*s*s*rho - delta*s*rho + env_q - 2*beta*(1+s*s)
                            assert val_q >= 0, f"E2 Quartic violated: {val_q}"
                else:
                    fvec15 = [0] * 15
                    fvec4 = [Fraction(sum(1 for p in pats if p == c), n) for c in range(4)]
                    for w0, w1 in itertools.product(range(n), repeat=2):
                        verts = (x1, x2, w0, w1)
                        sub = [[A[verts[i]][verts[j]] if i != j else 0 for j in range(4)] for i in range(4)]
                        fvec15[fE2_4_map[canon_flag(4, 2, sub)]] += 1
                    f15 = [Fraction(c, n2) for c in fvec15]
                    w_v4 = sum(f15[i] * f15[j] * Fraction(Q_v4[i][j], D2) for i in range(15) for j in range(15) if f15[i] and f15[j])
                    w_v6l = sum(f15[i] * v6_lin[i] for i in range(15))
                    w_v6s = sum(fvec4[i] * fvec4[j] * Fraction(Q_v6s[i][j], D2) for i in range(4) for j in range(4))
                    loc = w_v4 * s_v4 + (w_v6l + w_v6s) * s_v6
                    for nt in cert["e2_lin_terms"]:
                        lam = Fraction(int(nt["lam"][0]), int(nt["lam"][1]))
                        delta = Fraction(int(nt["delta"][0]), int(nt["delta"][1]))
                        kap = Fraction(int(nt["kap"][0]), int(nt["kap"][1]))
                        cs = up_coeffs_exact(beta, delta, kap, lam, is_bip=True)
                        val_up = cs[0]*rU + cs[1]*rD + cs[2]*rho + cs[3] + cs[4]*s + cs[5]*s*s + cs[6]*s*(rD-rU) + cs[7]*s*s*rho + cs[8]*s*rho
                        ys = [Fraction(int(v), D2) for v in nt["y_int"]]
                        loc += sum(f15[i] * ys[i] for i in range(15)) * val_up
                    for nt in cert["e2_sos_terms"]:
                        lam = Fraction(int(nt["lam"][0]), int(nt["lam"][1]))
                        delta = Fraction(int(nt["delta"][0]), int(nt["delta"][1]))
                        kap = Fraction(int(nt["kap"][0]), int(nt["kap"][1]))
                        cs = up_coeffs_exact(beta, delta, kap, lam, is_bip=True)
                        val_up = cs[0]*rU + cs[1]*rD + cs[2]*rho + cs[3] + cs[4]*s + cs[5]*s*s + cs[6]*s*(rD-rU) + cs[7]*s*s*rho + cs[8]*s*rho
                        Qm = gram_int(nt["V_int"], 4)
                        loc += sum(fvec4[i] * fvec4[j] * Fraction(Qm[i][j], D2) for i in range(4) for j in range(4)) * val_up
                    for nt in cert["e2q_terms"]:
                        t = Fraction(int(nt["t"][0]), int(nt["t"][1]))
                        delta = Fraction(int(nt["delta"][0]), int(nt["delta"][1]))
                        kap = Fraction(int(nt["kap"][0]), int(nt["kap"][1]))
                        y = Fraction(int(nt["y_int"]), D2)
                        q0 = t * (1 + 2 * t) / (2 * (1 + t) * (1 + t))
                        q2 = (1 + 2 * t + 3 * t * t) / (2 * t * (1 + t) * (1 + t))
                        q4 = Fraction(-1) / (2 * t * (1 + t) * (1 + t))
                        env_q = (Fraction(1, 2)*rho - 4*beta) * (q0 + q2*s*s + q4*(s**4))
                        alpha = Fraction(1, 2) + delta
                        val_q = alpha*rD + (1-alpha)*rU + kap*s*(rD-rU) - kap*s*s*rho - delta*s*rho + env_q - 2*beta*(1+s*s)
                        loc += y * val_q
                    total_L += loc / n2

    # 5. 3-seed t3_1 constraints
    rule3_specs = cert["rule3_specs"]
    ta3 = all_g[3][1][1]
    ta3_mask = ta3[0][1] | (ta3[0][2] << 1) | (ta3[1][2] << 2)
    for x0, x1, x2 in itertools.product(range(n), repeat=3):
        if (A[x0][x1] | (A[x0][x2] << 1) | (A[x1][x2] << 2)) != ta3_mask:
            continue
        pats = [A[v][x0] | (A[v][x1] << 1) | (A[v][x2] << 2) for v in range(n)]
        fvec6 = [Fraction(sum(1 for p in pats if p == c), n) for c in range(6)]
        for ri, rs in enumerate(rule3_specs):
            pset = set(rs["pats"])
            u_ind = [1 if p in pset else 0 for p in pats]
            u = Fraction(sum(u_ind), n); s = 1 - 2 * u
            rU = Fraction(sum(A[i][j] for i in range(n) for j in range(n) if u_ind[i] and u_ind[j]), n2)
            rD = Fraction(sum(A[i][j] for i in range(n) for j in range(n) if (not u_ind[i]) and (not u_ind[j])), n2)
            if check_soundness:
                for lam in (Fraction(1, 25), Fraction(1, 10), Fraction(3, 10)):
                    for delta, kap in ((Fraction(0), Fraction(0)), (Fraction(0), Fraction(1, 2)), (Fraction(1, 2), Fraction(0)), (Fraction(-1, 2), Fraction(0))):
                        cs = up_coeffs_exact(beta, delta, kap, lam, is_bip=bool(rs["is_bip"]))
                        val_up = cs[0]*rU + cs[1]*rD + cs[2]*rho + cs[3] + cs[4]*s + cs[5]*s*s + cs[6]*s*(rD-rU) + cs[7]*s*s*rho + cs[8]*s*rho
                        assert val_up >= 0, f"t3 rule {rs['name']} violated: {val_up}"
            else:
                for nt in cert["t3_terms"]:
                    if int(nt["rule_idx"]) != ri: continue
                    lam = Fraction(int(nt["lam"][0]), int(nt["lam"][1]))
                    delta = Fraction(int(nt["delta"][0]), int(nt["delta"][1]))
                    kap = Fraction(int(nt["kap"][0]), int(nt["kap"][1]))
                    cs = up_coeffs_exact(beta, delta, kap, lam, is_bip=bool(rs["is_bip"]))
                    val_up = cs[0]*rU + cs[1]*rD + cs[2]*rho + cs[3] + cs[4]*s + cs[5]*s*s + cs[6]*s*(rD-rU) + cs[7]*s*s*rho + cs[8]*s*rho
                    ys = [Fraction(int(v), D2) for v in nt["y_int"]]
                    total_L += sum(fvec6[pw] * ys[pw] for pw in range(6)) * val_up / (n ** 3)

    # 6. 4-seed constraints (ALL 11 UP rules + 2K2 9x9 Vise SOS + BOTH orthogonal 2K2 Vises!)
    rule4_specs = cert["rule4_specs"]
    Q_v9 = gram_int(cert["v9_2k2_sos_V_int"], 9) if cert["v9_2k2_sos_V_int"] else [[0]*9 for _ in range(9)]
    v8a = Fraction(int(cert["v8_2k2_a_int"]), D2)
    v8b = Fraction(int(cert["v8_2k2_b_int"]), D2)
    vp_2k2 = [0, 1, 2, 3, 4, 5, 8, 10, 12]
    crown = {3, 5, 10, 12}

    by_ti = {}
    for ki, rs in enumerate(rule4_specs):
        by_ti.setdefault(int(rs["ti"]), []).append((ki, rs))
    by_ti.setdefault(1, [])

    for ti, rlist in by_ti.items():
        ta = all_g[4][1][ti]
        ta_mask = 0; bit = 0
        for a in range(4):
            for b in range(a + 1, 4):
                if ta[a][b]: ta_mask |= 1 << bit
                bit += 1
        for tup in itertools.product(range(n), repeat=4):
            ok = True; bit = 0
            for a in range(4):
                for b in range(a + 1, 4):
                    if A[tup[a]][tup[b]] != ((ta_mask >> bit) & 1):
                        ok = False; break
                    bit += 1
                if not ok: break
            if not ok: continue
            pats = [A[v][tup[0]] | (A[v][tup[1]] << 1) | (A[v][tup[2]] << 2) | (A[v][tup[3]] << 3) for v in range(n)]
            for ki, rs in rlist:
                pset = set(rs["pats"])
                u_ind = [1 if p in pset else 0 for p in pats]
                u = Fraction(sum(u_ind), n); s = 1 - 2 * u
                rU = Fraction(sum(A[i][j] for i in range(n) for j in range(n) if u_ind[i] and u_ind[j]), n2)
                rD = Fraction(sum(A[i][j] for i in range(n) for j in range(n) if (not u_ind[i]) and (not u_ind[j])), n2)
                if check_soundness:
                    for lam in (Fraction(1, 25), Fraction(1, 10), Fraction(3, 10)):
                        for delta, kap in ((Fraction(0), Fraction(0)), (Fraction(0), Fraction(1, 2)), (Fraction(1, 2), Fraction(0)), (Fraction(-1, 2), Fraction(0))):
                            cs = up_coeffs_exact(beta, delta, kap, lam, is_bip=bool(rs["is_bip"]))
                            val_up = cs[0]*rU + cs[1]*rD + cs[2]*rho + cs[3] + cs[4]*s + cs[5]*s*s + cs[6]*s*(rD-rU) + cs[7]*s*s*rho + cs[8]*s*rho
                            assert val_up >= 0, f"t4 rule {rs['name']} violated: {val_up}"
                else:
                    for nt in cert["t4_terms"]:
                        if int(nt["rule_idx"]) != ki: continue
                        lam = Fraction(int(nt["lam"][0]), int(nt["lam"][1]))
                        delta = Fraction(int(nt["delta"][0]), int(nt["delta"][1]))
                        kap = Fraction(int(nt["kap"][0]), int(nt["kap"][1]))
                        y = Fraction(int(nt["y_int"]), D2)
                        cs = up_coeffs_exact(beta, delta, kap, lam, is_bip=bool(rs["is_bip"]))
                        val_up = cs[0]*rU + cs[1]*rD + cs[2]*rho + cs[3] + cs[4]*s + cs[5]*s*s + cs[6]*s*(rD-rU) + cs[7]*s*s*rho + cs[8]*s*rho
                        total_L += y * val_up / (n ** 4)
            if ti == 1:
                u_ind = [1 if p in crown else 0 for p in pats]
                rU = Fraction(sum(A[i][j] for i in range(n) for j in range(n) if u_ind[i] and u_ind[j]), n2)
                d_sz = Fraction(sum(1 for p in pats if p not in crown), n)
                a1 = Fraction(sum(1 for p in pats if p in (3, 5)), n)
                b1 = Fraction(sum(1 for p in pats if p in (10, 12)), n)
                a2 = Fraction(sum(1 for p in pats if p in (3, 10)), n)
                b2 = Fraction(sum(1 for p in pats if p in (5, 12)), n)
                s_v9 = Fraction(1, 4) * (rho - rU) - 2 * beta
                s_va = (Fraction(1, 2) - a1) * (Fraction(1, 2) - b1) * (rho - rU) - 2 * d_sz * d_sz * beta
                s_vb = (Fraction(1, 2) - a2) * (Fraction(1, 2) - b2) * (rho - rU) - 2 * d_sz * d_sz * beta
                if check_soundness:
                    assert s_v9 >= 0 and s_va >= 0 and s_vb >= 0, f"2K2 Vise violated: {s_v9}, {s_va}, {s_vb}"
                else:
                    fvec9 = [Fraction(sum(1 for p in pats if p == c), n) for c in vp_2k2]
                    w_v9 = sum(fvec9[i] * fvec9[j] * Fraction(Q_v9[i][j], D2) for i in range(9) for j in range(9))
                    total_L += (w_v9 * s_v9 + v8a * s_va + v8b * s_vb) / (n ** 4)

    return total_L


def main():
    cert_path = os.path.join(
        os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
        "certificates",
        "erdos128_n8_31_1250.json",
    )
    print("=== AUDIT 1: EXACT ZERO-FLOAT VERIFICATION OF 31/1250 ===", flush=True)
    L_frac, cert, all_g = verify_n8(cert_path, return_L=True)

    print("\n=== AUDIT 2: GRAPH ATLAS (N=7) & VF2 NON-ISOMORPHISM (N=8, 410 GRAPHS) ===", flush=True)
    # Atlas N=7 check
    atlas_tf7 = [G for G in nx.graph_atlas_g() if G.number_of_nodes() == 7 and sum(nx.triangles(G).values()) == 0]
    assert len(atlas_tf7) == 107 and len(all_g[7][0]) == 107
    print("  [PASS] N=7 matches Read & Wilson Graph Atlas 107/107!", flush=True)

    # VF2 pairwise non-isomorphism on all 410 N=8 graphs (grouped by degree sequence)
    keys8, adjs8 = all_g[8]
    by_deg = {}
    for h, A in enumerate(adjs8):
        G = nx.Graph()
        G.add_nodes_from(range(8))
        for i in range(8):
            for j in range(i + 1, 8):
                if A[i][j]: G.add_edge(i, j)
        assert sum(nx.triangles(G).values()) == 0
        ds = tuple(sorted(d for _, d in G.degree()))
        by_deg.setdefault(ds, []).append((h, G))
    pairs_checked = 0
    for ds, glist in by_deg.items():
        for i in range(len(glist)):
            for j in range(i + 1, len(glist)):
                assert not GraphMatcher(glist[i][1], glist[j][1]).is_isomorphic()
                pairs_checked += 1
    print(f"  [PASS] All 410 N=8 graphs triangle-free & VF2 pairwise non-isomorphic ({pairs_checked} same-deg-seq pairs checked)!", flush=True)

    print("\n=== AUDIT 3: EXTREMAL GRAPHON SOUNDNESS AT TRUE BETA (C5, PETERSEN, CLEBSCH) ===", flush=True)
    for gname, A, b_true in [
        ("C5", make_c5(), Fraction(1, 50)),
        ("Petersen", make_petersen(), Fraction(1, 50)),
        ("Clebsch", make_clebsch(), Fraction(1, 64)),
    ]:
        direct_graphon_L(A, cert, all_g, beta_override=b_true, check_soundness=True)
        print(f"  [PASS] {gname:10s} (true beta={b_true}): ALL 12 constraint families >= 0 in exact Fraction!", flush=True)

    print("\n=== AUDIT 4: BIT-FOR-BIT EXACT Fraction UNLABELING IDENTITY AUDIT ===", flush=True)
    for gname, A in [("C5 (5v)", make_c5()), ("Asym_7v (|Aut|=1, all 7 t4 types)", make_asym7())]:
        p8 = exact_blowup_p8(A, keys8)
        L_from_N8 = sum(p8[h] * L_frac[h] for h in range(410))
        L_direct = direct_graphon_L(A, cert, all_g, check_soundness=False)
        diff = L_from_N8 - L_direct
        print(f"  {gname:32s}: L_N8 = {frac_dec(L_from_N8, 12)}, L_direct = {frac_dec(L_direct, 12)}, exact diff = {diff}", flush=True)
        assert diff == 0, f"UNLABELING MISMATCH on {gname}: diff = {diff}"
        assert L_direct < 0, f"Expected L_direct < 0 on {gname}"
    print("\n[ALL 4 INDEPENDENT AUDITS PASSED BIT-FOR-BIT WITH EXACT ZERO DIFFERENCE!]", flush=True)


if __name__ == "__main__":
    main()
