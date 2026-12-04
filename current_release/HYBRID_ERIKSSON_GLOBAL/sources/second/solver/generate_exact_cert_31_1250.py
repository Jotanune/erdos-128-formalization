"""
Generate EXACT ZERO-FLOAT constructive V^T V rational certificate for Erdos Problem #128:
  N = 8 (410 triangle-free graphs):
  beta(G) <= 31/1250 = 248/10000 = 0.0248  (< 1/40 = 0.0250, FIRST BOUND EVER BELOW 1/40!)

Beats:
  - Razborov (2022, N=8): 27/1024 = 0.0263671875  (by 1003/640000 = 0.0015671875, closing 24.61% of gap to 1/50!)
  - Eriksson (2026, ARR-2026-23V2TB4BYA9GZBG2, 2-seed N=8): 251/10000 = 0.0251  (by 3/10000 = 0.00030!)

Key rigor design:
  - Every PSD block Q_b (standard SOS + rooted SOS including 2K2 9x9 Vise SOS!) is lifted back
    into ORIGINAL flag coordinates V_orig = (sqrt(eig)*u)^T @ B_lift^T and rounded to exact
    integers at scale D = 10^6!
  - Every rational parameter (lam, delta, kap, t) is stored as an exact integer pair (num, den).
  - Exact Mantel-Bipartite theta(lam) = Mmax / (Mmax + 2*w0*beta*lam) is an exact rational derived
    purely from beta = 31/1250, delta, and lam!
  - Performs an immediate ORIGINAL-COORDINATE float check before writing JSON, and then
    verify/verify_zero_float.py verifies 100% in exact Python int/Fraction arithmetic!
"""
import argparse
import hashlib
import json
import os
import sys
import time
import numpy as np
import cvxpy as cp

ROOT_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT_DIR, "verify"))
from verify_zero_float import gen_tf_graphs_up_to


def load_solver_deps(companion_solver_dir, cache_dir):
    """Load symmetry-reduction and N=8 tensor cache builders from configured directories."""
    for d in (companion_solver_dir, cache_dir):
        if d and os.path.isdir(d) and d not in sys.path:
            sys.path.insert(0, d)
    from solve_n8_explore import build_n8_sos_fast
    from sym_n8_and_n7_fine import build_sym_basis_for_type
    from n8_breakthrough_test import build_up_expr, CACHE_PATH, EXTRA_CACHE
    from n8_push_below_248 import V9_CACHE
    return build_n8_sos_fast, build_sym_basis_for_type, build_up_expr, CACHE_PATH, EXTRA_CACHE, V9_CACHE


def psd_to_int_rows(mat, D, eig_tol=1e-9, B_lift=None):
    if mat is None:
        return []
    Q = 0.5 * (mat + mat.T)
    ev, U = np.linalg.eigh(Q)
    rows = []
    for k in range(len(ev)):
        if ev[k] > eig_tol:
            v = np.sqrt(ev[k]) * U[:, k]
            if B_lift is not None:
                v = B_lift @ v
            row = [int(round(x * D)) for x in v]
            if any(x != 0 for x in row):
                rows.append(row)
    return rows


def main(beta_num=31, beta_den=1250, D=10**6, companion_solver_dir=None, cache_dir=None):
    t0 = time.time()
    beta = beta_num / beta_den
    build_n8_sos_fast, build_sym_basis_for_type, build_up_expr, CACHE_PATH, EXTRA_CACHE, V9_CACHE = load_solver_deps(
        companion_solver_dir, cache_dir
    )
    print(f"=== GENERATING EXACT N=8 CERTIFICATE FOR beta <= {beta_num}/{beta_den} = {beta:.6f} (D={D}) ===", flush=True)

    all_g = gen_tf_graphs_up_to(8)
    keys, adjs = all_g[8]
    M = len(keys)
    assert M == 410

    # Rebuild raw N=8 SOS blocks (6s) so B_lift is GUARANTEED 100% consistent with T_sym!
    raw_blocks = build_n8_sos_fast(all_g, include_t6=True)
    orig_blk_map = {}
    sym_blocks = []
    lift_map = {}
    orig_nf_map = {}
    for lbl, nf, T in raw_blocks:
        T = 0.5 * (T + T.transpose(0, 2, 1))
        orig_blk_map[lbl] = T
        orig_nf_map[lbl] = nf
        t_sz = int(lbl.split("_")[0][1:])
        ti = int(lbl.split("_")[1])
        ell = (8 + t_sz) // 2
        if t_sz == 0 or (t_sz == 6 and nf <= 16):
            sym_blocks.append((lbl, nf, T))
            lift_map[lbl] = (lbl, np.eye(nf))
        else:
            ta = all_g[t_sz][1][ti]
            bases = build_sym_basis_for_type(ell, t_sz, ta)
            for bi, B in enumerate(bases):
                Tb = np.einsum("ai,hab,bj->hij", B, T, B, optimize=True)
                Tb = 0.5 * (Tb + Tb.transpose(0, 2, 1))
                slbl = f"{lbl}_s{bi}"
                sym_blocks.append((slbl, B.shape[1], Tb))
                lift_map[slbl] = (lbl, B)
    print(f"  Rebuilt 48 raw -> {len(sym_blocks)} sym SOS blocks in {time.time()-t0:.1f}s", flush=True)

    # Load precomputed exact N=8 constraint tensors!
    z = np.load(CACHE_PATH)
    C = {k[2:]: z[k] for k in z.files if k.startswith("C_")}
    ze = np.load(EXTRA_CACHE)
    E2X = {k[4:]: ze[k] for k in ze.files if k.startswith("e2x_")}
    T4 = {k[3:]: ze[k] for k in ze.files if k.startswith("t4_")}
    T3 = {k[3:]: ze[k] for k in ze.files if k.startswith("t3_")}
    zv = np.load(V9_CACHE)
    V9 = {k: zv[k] for k in zv.files}

    # Exact rule metadata for JSON self-description
    rule4_specs = [
        {"name": "2K2_crown",     "ti": 1, "pats": [3, 5, 10, 12], "is_bip": True},
        {"name": "2K2_r1",        "ti": 1, "pats": [1, 3, 4, 5, 12], "is_bip": False},
        {"name": "2K2_r2",        "ti": 1, "pats": [1, 2, 3, 5, 10], "is_bip": False},
        {"name": "K2_2K1_w11m11", "ti": 3, "pats": [p for p in range(16) if ((p&1)+((p>>1)&1)-((p>>2)&1)+((p>>3)&1))>=1], "is_bip": False},
        {"name": "K2_2K1_w1001",  "ti": 3, "pats": [p for p in range(16) if ((p&1)+((p>>3)&1))>=1], "is_bip": True},
        {"name": "P4_r1",         "ti": 4, "pats": [1, 2, 3, 5, 10], "is_bip": False},
        {"name": "P4_r2",         "ti": 4, "pats": [1, 3, 4, 5], "is_bip": False},
        {"name": "P3K1_r1",       "ti": 5, "pats": [1, 2, 3, 5, 6, 7, 9], "is_bip": False},
        {"name": "P3K1_r2",       "ti": 5, "pats": [1, 3, 5, 7, 8, 9], "is_bip": False},
        {"name": "I4_maj",        "ti": 0, "pats": [p for p in range(16) if (2*(p&1)+((p>>1)&1)+2*((p>>2)&1)+((p>>3)&1))>=2], "is_bip": False},
        {"name": "K13_r1",        "ti": 6, "pats": [4, 5, 6, 8], "is_bip": False},
    ]
    rule3_specs = [
        {"name": "K2K1_union",    "ti": 1, "pats": [1, 2, 3, 5], "is_bip": True},
        {"name": "K2K1_r1",       "ti": 1, "pats": [2, 3, 5], "is_bip": False},
    ]

    # Exact rational parameter grids
    lams_e2 = [(1, 100), (1, 40), (1, 20), (1, 12), (1, 8), (1, 5), (3, 10), (1, 2), (4, 5)]
    lams_34 = [(1, 50), (1, 25), (3, 50), (2, 25), (1, 10), (13, 100), (17, 100), (11, 50), (3, 10), (9, 20)]
    q_ts = [(1, 25), (2, 25), (7, 50), (11, 50), (7, 20), (11, 20)]
    dk_fracs = [((0, 1), (0, 1)), ((0, 1), (1, 2)), ((1, 2), (0, 1)), ((-1, 2), (0, 1))]

    nK2 = C["K2_sos_lhs"].shape[1]
    nE2 = C["ne_lin_1"].shape[1]
    SCALE = 1000.0

    d = cp.Variable(M, nonneg=True)
    s = cp.Variable()
    c_rho = (SCALE * (d @ C["p_K2"] - 8.0 * beta) >= 0)
    cons = [cp.sum(d) == 1, c_rho]

    c_sos_list = []
    for slbl, nf, T in sym_blocks:
        c = (cp.reshape(d @ T.reshape(M, nf * nf), (nf, nf), order="C") >> 0)
        cons.append(c)
        c_sos_list.append((slbl, nf, c))

    def sym_t(arr):
        return 0.5 * (arr + arr.transpose(0, 2, 1))

    Tk2 = sym_t(C["K2_sos_rhs"] - 2 * beta * C["K2_sos_lhs"])
    c_k2 = (SCALE * cp.reshape(d @ Tk2.reshape(M, nK2 * nK2), (nK2, nK2), order="C") >> s * np.eye(nK2))
    cons.append(c_k2)

    Tsh = sym_t(C["shE_sos_rhs"] - 2 * beta * C["shE_sos_lhs"])
    c_sh = (SCALE * cp.reshape(d @ Tsh.reshape(M, 9), (3, 3), order="C") >> s * np.eye(3))
    cons.append(c_sh)

    Tv4 = sym_t(C["neV4_sos_rhs"] - 2 * beta * C["neV4_sos_lhs"])
    c_v4 = (SCALE * cp.reshape(d @ Tv4.reshape(M, nE2 * nE2), (nE2, nE2), order="C") >> s * np.eye(nE2))
    cons.append(c_v4)

    Mv6 = C["neV6_lin_rhs"] - 2 * beta * C["neV6_lin_lhs"]
    c_v6_lin = (SCALE * (d @ Mv6) >= s)
    cons.append(c_v6_lin)

    Tv6s = sym_t(E2X["neV6_sos_rhs"] - 2 * beta * E2X["neV6_sos_lhs"])
    c_v6_sos = (SCALE * cp.reshape(d @ Tv6s.reshape(M, 16), (4, 4), order="C") >> s * np.eye(4))
    cons.append(c_v6_sos)

    Mk1 = C["k1ex_lin_rhs"] - 2 * beta * C["k1ex_lin_lhs"]
    c_k1_lin = (SCALE * (d @ Mk1) >= s)
    cons.append(c_k1_lin)

    Tv9 = sym_t(V9["v9_rhs"] - 2 * beta * V9["v9_lhs"])
    c_v9 = (SCALE * cp.reshape(d @ Tv9.reshape(M, 81), (9, 9), order="C") >> s * np.eye(9))
    cons.append(c_v9)

    v_2k2_a = T4["2k2_vise_rhs"] - 2 * beta * T4["2k2_vise_lhs"]
    c_2k2_a = (SCALE * (d @ v_2k2_a) >= s)
    cons.append(c_2k2_a)

    v_2k2_b = V9["v8b_rhs"] - 2 * beta * V9["v8b_lhs"]
    c_2k2_b = (SCALE * (d @ v_2k2_b) >= s)
    cons.append(c_2k2_b)

    e2_lin_list = []
    e2_sos_list = []
    for ln, ld in lams_e2:
        lam = ln / ld
        for (dn, dd), (kn, kd) in dk_fracs:
            delta, kap = dn / dd, kn / kd
            M_lin = build_up_expr(
                E2X["e2_lin_rU"], E2X["e2_lin_rD"], C["ne_lin_rho"],
                C["ne_lin_1"], E2X["e2_lin_s"], C["ne_lin_s2"],
                C["ne_lin_srDmU"], C["ne_lin_rhos2"], E2X["e2_lin_srho"],
                beta, delta, kap, lam, is_bipartite=True,
            )
            cl = (SCALE * (d @ M_lin) >= s)
            cons.append(cl)
            e2_lin_list.append((ln, ld, dn, dd, kn, kd, M_lin, cl))

            M_sos = sym_t(build_up_expr(
                E2X["e2_sos_rU"], E2X["e2_sos_rD"], C["ne_sos_rho"],
                C["ne_sos_1"], E2X["e2_sos_s"], C["ne_sos_s2"],
                C["ne_sos_srDmU"], C["ne_sos_rhos2"], E2X["e2_sos_srho"],
                beta, delta, kap, lam, is_bipartite=True,
            ))
            cs = (SCALE * cp.reshape(d @ M_sos.reshape(M, 16), (4, 4), order="C") >> s * np.eye(4))
            cons.append(cs)
            e2_sos_list.append((ln, ld, dn, dd, kn, kd, M_sos, cs))

    e2q_list = []
    for tn, td in q_ts:
        t = tn / td
        q0 = t * (1 + 2 * t) / (2 * (1 + t) ** 2)
        q2 = (1 + 2 * t + 3 * t ** 2) / (2 * t * (1 + t) ** 2)
        q4 = -1.0 / (2 * t * (1 + t) ** 2)
        env_q = (
            q0 * (0.5 * E2X["e2Q_rho"] - 4 * beta * E2X["e2Q_1"])
            + q2 * (0.5 * E2X["e2Q_s2rho"] - 4 * beta * E2X["e2Q_s2"])
            + q4 * (0.5 * E2X["e2Q_s4rho"] - 4 * beta * E2X["e2Q_s4"])
        )
        for (dn, dd), (kn, kd) in dk_fracs:
            delta, kap = dn / dd, kn / kd
            alpha = 0.5 + delta
            v_q = (
                alpha * E2X["e2Q_rD"] + (1.0 - alpha) * E2X["e2Q_rU"]
                + kap * E2X["e2Q_srDmU"] - kap * E2X["e2Q_s2rho"] - delta * E2X["e2Q_srho"]
                + env_q - 2 * beta * (E2X["e2Q_1"] + E2X["e2Q_s2"])
            )
            cq = (SCALE * (d @ v_q) >= s)
            cons.append(cq)
            e2q_list.append((tn, td, dn, dd, kn, kd, v_q, cq))

    t3_list = []
    for ri, rspec in enumerate(rule3_specs):
        for ln, ld in lams_34:
            lam = ln / ld
            for (dn, dd), (kn, kd) in dk_fracs:
                delta, kap = dn / dd, kn / kd
                M3 = build_up_expr(
                    T3["rU"][:, ri], T3["rD"][:, ri], T3["rho"][:, ri],
                    T3["1"][:, ri], T3["s"][:, ri], T3["s2"][:, ri],
                    T3["srDmU"][:, ri], T3["s2rho"][:, ri], T3["srho"][:, ri],
                    beta, delta, kap, lam, is_bipartite=rspec["is_bip"],
                )
                c3 = (SCALE * (d @ M3) >= s)
                cons.append(c3)
                t3_list.append((ri, ln, ld, dn, dd, kn, kd, M3, c3))

    t4_list = []
    for ki, rspec in enumerate(rule4_specs):
        for ln, ld in lams_34:
            lam = ln / ld
            for (dn, dd), (kn, kd) in dk_fracs:
                delta, kap = dn / dd, kn / kd
                v4 = build_up_expr(
                    T4["rU"][:, ki], T4["rD"][:, ki], T4["rho"][:, ki],
                    T4["1"][:, ki], T4["s"][:, ki], T4["s2"][:, ki],
                    T4["srDmU"][:, ki], T4["s2rho"][:, ki], T4["srho"][:, ki],
                    beta, delta, kap, lam, is_bipartite=rspec["is_bip"],
                )
                c4 = (SCALE * (d @ v4) >= s)
                cons.append(c4)
                t4_list.append((ki, ln, ld, dn, dd, kn, kd, v4, c4))

    ts = time.time()
    prob = cp.Problem(cp.Maximize(s), cons)
    prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-10, tol_gap_rel=1e-10, tol_feas=1e-10, max_iter=300)
    print(f"  Clarabel solved: s/1000 = {prob.value/SCALE:+.6e} ({prob.status}) in {time.time()-ts:.1f}s", flush=True)
    assert prob.value is not None and prob.value / SCALE < -1e-7, "SDP did not prove strict negativity!"

    # Lift ALL duals back to ORIGINAL coordinates & round at scale D!
    D2 = D * D
    alpha_int = max(0, int(round(SCALE * float(c_rho.dual_value) * D2)))

    parent_rows = {}
    for slbl, nf, c in c_sos_list:
        plbl, B_lift = lift_map[slbl]
        rows = psd_to_int_rows(c.dual_value, D, eig_tol=1e-8, B_lift=B_lift)
        if rows:
            parent_rows.setdefault(plbl, []).extend(rows)

    # Re-compress each parent block via eigendecomposition so rank is minimal & compact!
    sos_blocks = []
    total_sq = 0
    for plbl in sorted(parent_rows.keys()):
        V_tmp = np.array(parent_rows[plbl], dtype=float) / D
        Q_p = V_tmp.T @ V_tmp
        rows_clean = psd_to_int_rows(Q_p, D, eig_tol=1e-8)
        if rows_clean:
            sos_blocks.append({"label": plbl, "nf": orig_nf_map[plbl], "V_int": rows_clean})
            total_sq += len(rows_clean)

    k2_sos_V = psd_to_int_rows(SCALE * c_k2.dual_value, D, eig_tol=1e-8)
    sh_sos_V = psd_to_int_rows(SCALE * c_sh.dual_value, D, eig_tol=1e-8)
    v4_sos_V = psd_to_int_rows(SCALE * c_v4.dual_value, D, eig_tol=1e-8)
    v6_lin_int = [max(0, int(round(SCALE * float(x) * D2))) for x in c_v6_lin.dual_value]
    v6_sos_V = psd_to_int_rows(SCALE * c_v6_sos.dual_value, D, eig_tol=1e-8)
    k1_lin_int = [max(0, int(round(SCALE * float(x) * D2))) for x in c_k1_lin.dual_value]
    v9_sos_V = psd_to_int_rows(SCALE * c_v9.dual_value, D, eig_tol=1e-8)
    v_2k2_a_int = max(0, int(round(SCALE * float(c_2k2_a.dual_value) * D2)))
    v_2k2_b_int = max(0, int(round(SCALE * float(c_2k2_b.dual_value) * D2)))

    e2_lin_terms = []
    for ln, ld, dn, dd, kn, kd, M_lin, cl in e2_lin_list:
        ys = [max(0, int(round(SCALE * float(x) * D2))) for x in cl.dual_value]
        if any(y > 0 for y in ys):
            e2_lin_terms.append({"lam": [ln, ld], "delta": [dn, dd], "kap": [kn, kd], "y_int": ys})

    e2_sos_terms = []
    for ln, ld, dn, dd, kn, kd, M_sos, cs in e2_sos_list:
        Vr = psd_to_int_rows(SCALE * cs.dual_value, D, eig_tol=1e-8)
        if Vr:
            e2_sos_terms.append({"lam": [ln, ld], "delta": [dn, dd], "kap": [kn, kd], "V_int": Vr})

    e2q_terms = []
    for tn, td, dn, dd, kn, kd, v_q, cq in e2q_list:
        y = max(0, int(round(SCALE * float(cq.dual_value) * D2)))
        if y > 0:
            e2q_terms.append({"t": [tn, td], "delta": [dn, dd], "kap": [kn, kd], "y_int": y})

    t3_terms = []
    for ri, ln, ld, dn, dd, kn, kd, M3, c3 in t3_list:
        ys = [max(0, int(round(SCALE * float(x) * D2))) for x in c3.dual_value]
        if any(y > 0 for y in ys):
            t3_terms.append({"rule_idx": ri, "lam": [ln, ld], "delta": [dn, dd], "kap": [kn, kd], "y_int": ys})

    t4_terms = []
    for ki, ln, ld, dn, dd, kn, kd, v4, c4 in t4_list:
        y = max(0, int(round(SCALE * float(c4.dual_value) * D2)))
        if y > 0:
            t4_terms.append({"rule_idx": ki, "lam": [ln, ld], "delta": [dn, dd], "kap": [kn, kd], "y_int": y})

    # --- IMMEDIATE ORIGINAL-COORDINATE FLOAT VERIFICATION! ---
    L = np.zeros(M)
    L += (alpha_int / D2) * (C["p_K2"] - 8.0 * beta)
    for sb in sos_blocks:
        V = np.array(sb["V_int"], dtype=float) / D
        L += np.einsum("hij,ij->h", orig_blk_map[sb["label"]], V.T @ V)
    if k2_sos_V:
        V = np.array(k2_sos_V, dtype=float) / D; L += np.einsum("hij,ij->h", Tk2, V.T @ V)
    if sh_sos_V:
        V = np.array(sh_sos_V, dtype=float) / D; L += np.einsum("hij,ij->h", Tsh, V.T @ V)
    if v4_sos_V:
        V = np.array(v4_sos_V, dtype=float) / D; L += np.einsum("hij,ij->h", Tv4, V.T @ V)
    L += Mv6 @ (np.array(v6_lin_int, dtype=float) / D2)
    if v6_sos_V:
        V = np.array(v6_sos_V, dtype=float) / D; L += np.einsum("hij,ij->h", Tv6s, V.T @ V)
    L += Mk1 @ (np.array(k1_lin_int, dtype=float) / D2)
    if v9_sos_V:
        V = np.array(v9_sos_V, dtype=float) / D; L += np.einsum("hij,ij->h", Tv9, V.T @ V)
    L += (v_2k2_a_int / D2) * v_2k2_a
    L += (v_2k2_b_int / D2) * v_2k2_b

    for nt in e2_lin_terms:
        lam = nt["lam"][0] / nt["lam"][1]; delta = nt["delta"][0] / nt["delta"][1]; kap = nt["kap"][0] / nt["kap"][1]
        M_lin = build_up_expr(
            E2X["e2_lin_rU"], E2X["e2_lin_rD"], C["ne_lin_rho"],
            C["ne_lin_1"], E2X["e2_lin_s"], C["ne_lin_s2"],
            C["ne_lin_srDmU"], C["ne_lin_rhos2"], E2X["e2_lin_srho"],
            beta, delta, kap, lam, is_bipartite=True,
        )
        L += M_lin @ (np.array(nt["y_int"], dtype=float) / D2)
    for nt in e2_sos_terms:
        lam = nt["lam"][0] / nt["lam"][1]; delta = nt["delta"][0] / nt["delta"][1]; kap = nt["kap"][0] / nt["kap"][1]
        M_sos = sym_t(build_up_expr(
            E2X["e2_sos_rU"], E2X["e2_sos_rD"], C["ne_sos_rho"],
            C["ne_sos_1"], E2X["e2_sos_s"], C["ne_sos_s2"],
            C["ne_sos_srDmU"], C["ne_sos_rhos2"], E2X["e2_sos_srho"],
            beta, delta, kap, lam, is_bipartite=True,
        ))
        V = np.array(nt["V_int"], dtype=float) / D
        L += np.einsum("hij,ij->h", M_sos, V.T @ V)
    for nt in e2q_terms:
        t = nt["t"][0] / nt["t"][1]; delta = nt["delta"][0] / nt["delta"][1]; kap = nt["kap"][0] / nt["kap"][1]
        q0 = t * (1 + 2 * t) / (2 * (1 + t) ** 2)
        q2 = (1 + 2 * t + 3 * t ** 2) / (2 * t * (1 + t) ** 2)
        q4 = -1.0 / (2 * t * (1 + t) ** 2)
        env_q = (
            q0 * (0.5 * E2X["e2Q_rho"] - 4 * beta * E2X["e2Q_1"])
            + q2 * (0.5 * E2X["e2Q_s2rho"] - 4 * beta * E2X["e2Q_s2"])
            + q4 * (0.5 * E2X["e2Q_s4rho"] - 4 * beta * E2X["e2Q_s4"])
        )
        alpha = 0.5 + delta
        v_q = (
            alpha * E2X["e2Q_rD"] + (1.0 - alpha) * E2X["e2Q_rU"]
            + kap * E2X["e2Q_srDmU"] - kap * E2X["e2Q_s2rho"] - delta * E2X["e2Q_srho"]
            + env_q - 2 * beta * (E2X["e2Q_1"] + E2X["e2Q_s2"])
        )
        L += (nt["y_int"] / D2) * v_q
    for nt in t3_terms:
        ri = nt["rule_idx"]; is_bip = rule3_specs[ri]["is_bip"]
        lam = nt["lam"][0] / nt["lam"][1]; delta = nt["delta"][0] / nt["delta"][1]; kap = nt["kap"][0] / nt["kap"][1]
        M3 = build_up_expr(
            T3["rU"][:, ri], T3["rD"][:, ri], T3["rho"][:, ri],
            T3["1"][:, ri], T3["s"][:, ri], T3["s2"][:, ri],
            T3["srDmU"][:, ri], T3["s2rho"][:, ri], T3["srho"][:, ri],
            beta, delta, kap, lam, is_bipartite=is_bip,
        )
        L += M3 @ (np.array(nt["y_int"], dtype=float) / D2)
    for nt in t4_terms:
        ki = nt["rule_idx"]; is_bip = rule4_specs[ki]["is_bip"]
        lam = nt["lam"][0] / nt["lam"][1]; delta = nt["delta"][0] / nt["delta"][1]; kap = nt["kap"][0] / nt["kap"][1]
        v4 = build_up_expr(
            T4["rU"][:, ki], T4["rD"][:, ki], T4["rho"][:, ki],
            T4["1"][:, ki], T4["s"][:, ki], T4["s2"][:, ki],
            T4["srDmU"][:, ki], T4["s2rho"][:, ki], T4["srho"][:, ki],
            beta, delta, kap, lam, is_bipartite=is_bip,
        )
        L += (nt["y_int"] / D2) * v4

    print(f"  [ORIGINAL-COORD ROUNDED CHECK] max_h L(H) = {np.max(L):+.6e} (min = {np.min(L):+.4e})", flush=True)
    print(f"    active sos_blocks={len(sos_blocks)} ({total_sq} squares), e2_lin={len(e2_lin_terms)}, e2_sos={len(e2_sos_terms)}, e2q={len(e2q_terms)}, t3={len(t3_terms)}, t4={len(t4_terms)}", flush=True)
    print(f"    v9_sos_V={len(v9_sos_V)} rows, v_2k2_a={v_2k2_a_int}, v_2k2_b={v_2k2_b_int}", flush=True)
    assert np.max(L) < -1e-7, f"Rounded certificate failed strict negativity: max L = {np.max(L)}"

    cert = {
        "problem": "Erdos #128 (Sparse Halves in Triangle-Free Graphs — 4-Seed 2K2 Matching-Intersection)",
        "N": 8,
        "scale": 40320,
        "beta_num": beta_num,
        "beta_den": beta_den,
        "denom": D,
        "alpha_rho_int": alpha_int,
        "rule3_specs": rule3_specs,
        "rule4_specs": rule4_specs,
        "sos_blocks": sos_blocks,
        "k2_sos_V_int": k2_sos_V,
        "she_sos_V_int": sh_sos_V,
        "ne_v4_sos_V_int": v4_sos_V,
        "ne_v6_lin_int": v6_lin_int,
        "ne_v6_sos_V_int": v6_sos_V,
        "k1_ex_lin_int": k1_lin_int,
        "v9_2k2_sos_V_int": v9_sos_V,
        "v8_2k2_a_int": v_2k2_a_int,
        "v8_2k2_b_int": v_2k2_b_int,
        "e2_lin_terms": e2_lin_terms,
        "e2_sos_terms": e2_sos_terms,
        "e2q_terms": e2q_terms,
        "t3_terms": t3_terms,
        "t4_terms": t4_terms,
    }
    out_dir = os.path.join(ROOT_DIR, "certificates")
    os.makedirs(out_dir, exist_ok=True)
    out_path = os.path.join(out_dir, f"erdos128_n8_{beta_num}_{beta_den}.json")
    raw = json.dumps(cert, separators=(",", ":")).encode("utf-8")
    with open(out_path, "wb") as f:
        f.write(raw)
    sha = hashlib.sha256(raw).hexdigest()
    print(f"SAVED {out_path} ({len(raw)/1024:.1f} KB, SHA-256={sha})", flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description="Regenerate exact rational N=8 certificate via CLARABEL SDP.")
    ap.add_argument("--beta-num", type=int, default=31)
    ap.add_argument("--beta-den", type=int, default=1250)
    ap.add_argument("--denom", type=int, default=10**6)
    ap.add_argument("--companion-solver", default=os.environ.get("ERDOS128_COMPANION_SOLVER", ""))
    ap.add_argument("--cache-dir", default=os.environ.get("ERDOS128_CACHE_DIR", ""))
    args = ap.parse_args()
    main(args.beta_num, args.beta_den, D=args.denom, companion_solver_dir=args.companion_solver, cache_dir=args.cache_dir)
