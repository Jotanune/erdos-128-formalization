"""
Exact N=8 SDP Bisection (0.0245 .. 0.0250) and Leave-One-Out Family Ablation at beta = 0.02495.

Reproduces the Section 5 leave-one-out ablation (confirming that 4-seed constraints are strictly
essential to cross beta = 0.02495 < 1/40) and extracts the tight boundary dual pseudographon d*_8
archived in `certificates/d_star_n8_tight.json`.
"""
import argparse
import json
import os
import sys
import time
import numpy as np
import cvxpy as cp

ROOT_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT_DIR, "verify"))
from verify_zero_float import gen_tf_graphs_up_to


def main(companion_solver_dir="", cache_dir="", save_dstar=False):
    for d in (companion_solver_dir, cache_dir):
        if d and os.path.isdir(d) and d not in sys.path:
            sys.path.insert(0, d)
    from n8_breakthrough_test import build_up_expr, CACHE_PATH, EXTRA_CACHE

    all_g = gen_tf_graphs_up_to(8)
    keys, _ = all_g[8]
    M = len(keys)

    z = np.load(CACHE_PATH)
    C = {k[2:]: z[k] for k in z.files if k.startswith("C_")}
    sym_blocks = [(k[4:], z[k].shape[1], z[k]) for k in sorted(z.files) if k.startswith("sym_")]

    ze = np.load(EXTRA_CACHE)
    E2X = {k[4:]: ze[k] for k in ze.files if k.startswith("e2x_")}
    T4 = {k[3:]: ze[k] for k in ze.files if k.startswith("t4_")}
    T3 = {k[3:]: ze[k] for k in ze.files if k.startswith("t3_")}

    rule_is_bip = [True, False, False, False, True, False, False, False, False, False, False]
    blks_flat = [(nf, T.reshape(M, nf * nf)) for _, nf, T in sym_blocks]
    nK2 = C["K2_sos_lhs"].shape[1]
    nE2 = C["ne_lin_1"].shape[1]
    SCALE = 1000.0
    lams_e2 = [0.015, 0.04, 0.08, 0.14, 0.24, 0.42, 0.75]
    lams_34 = [0.02, 0.06, 0.11, 0.18, 0.28, 0.45]
    dk_all = [(0.0, 0.0), (0.0, 0.5), (0.5, 0.0), (-0.5, 0.0)]
    dk_base = [(0.0, 0.0), (0.0, 0.5)]

    def solve_cfg(beta, use_asym_e2=True, use_quartic=True, use_t3=True, use_t4=True, use_nev6_sos=True):
        ts = time.time()
        d = cp.Variable(M, nonneg=True)
        s = cp.Variable()
        cons = [cp.sum(d) == 1, SCALE * (d @ C["p_K2"] - 8.0 * beta) >= 0]
        for nf, Tf in blks_flat:
            cons.append(cp.reshape(d @ Tf, (nf, nf), order="C") >> 0)
        Tk2 = (C["K2_sos_rhs"] - 2 * beta * C["K2_sos_lhs"]).reshape(M, nK2 * nK2)
        cons.append(SCALE * cp.reshape(d @ Tk2, (nK2, nK2), order="C") >> s * np.eye(nK2))
        Tsh = (C["shE_sos_rhs"] - 2 * beta * C["shE_sos_lhs"]).reshape(M, 9)
        cons.append(SCALE * cp.reshape(d @ Tsh, (3, 3), order="C") >> s * np.eye(3))
        Tv4 = (C["neV4_sos_rhs"] - 2 * beta * C["neV4_sos_lhs"]).reshape(M, nE2 * nE2)
        cons.append(SCALE * cp.reshape(d @ Tv4, (nE2, nE2), order="C") >> s * np.eye(nE2))
        cons.append(SCALE * (d @ (C["neV6_lin_rhs"] - 2 * beta * C["neV6_lin_lhs"])) >= s)
        cons.append(SCALE * (d @ (C["k1ex_lin_rhs"] - 2 * beta * C["k1ex_lin_lhs"])) >= s)

        if use_nev6_sos:
            Tv6s = (E2X["neV6_sos_rhs"] - 2 * beta * E2X["neV6_sos_lhs"]).reshape(M, 16)
            cons.append(SCALE * cp.reshape(d @ Tv6s, (4, 4), order="C") >> s * np.eye(4))

        dk_e2 = dk_all if use_asym_e2 else dk_base
        for lam in lams_e2:
            for delta, kap in dk_e2:
                M_lin = build_up_expr(
                    E2X["e2_lin_rU"], E2X["e2_lin_rD"], C["ne_lin_rho"],
                    C["ne_lin_1"], E2X["e2_lin_s"], C["ne_lin_s2"],
                    C["ne_lin_srDmU"], C["ne_lin_rhos2"], E2X["e2_lin_srho"],
                    beta, delta, kap, lam, is_bipartite=use_asym_e2,
                )
                cons.append(SCALE * (d @ M_lin) >= s)
                M_sos = build_up_expr(
                    E2X["e2_sos_rU"], E2X["e2_sos_rD"], C["ne_sos_rho"],
                    C["ne_sos_1"], E2X["e2_sos_s"], C["ne_sos_s2"],
                    C["ne_sos_srDmU"], C["ne_sos_rhos2"], E2X["e2_sos_srho"],
                    beta, delta, kap, lam, is_bipartite=use_asym_e2,
                ).reshape(M, 16)
                cons.append(SCALE * cp.reshape(d @ M_sos, (4, 4), order="C") >> s * np.eye(4))

        if use_quartic:
            for t in (0.04, 0.08, 0.14, 0.22, 0.35, 0.55):
                q0 = t * (1 + 2 * t) / (2 * (1 + t) ** 2)
                q2 = (1 + 2 * t + 3 * t ** 2) / (2 * t * (1 + t) ** 2)
                q4 = -1.0 / (2 * t * (1 + t) ** 2)
                env_q = (
                    q0 * (0.5 * E2X["e2Q_rho"] - 4 * beta * E2X["e2Q_1"])
                    + q2 * (0.5 * E2X["e2Q_s2rho"] - 4 * beta * E2X["e2Q_s2"])
                    + q4 * (0.5 * E2X["e2Q_s4rho"] - 4 * beta * E2X["e2Q_s4"])
                )
                for delta, kap in dk_all:
                    alpha = 0.5 + delta
                    v_q = (
                        alpha * E2X["e2Q_rD"] + (1.0 - alpha) * E2X["e2Q_rU"]
                        + kap * E2X["e2Q_srDmU"] - kap * E2X["e2Q_s2rho"] - delta * E2X["e2Q_srho"]
                        + env_q - 2 * beta * (E2X["e2Q_1"] + E2X["e2Q_s2"])
                    )
                    cons.append(SCALE * (d @ v_q) >= s)

        if use_t3:
            for ri, is_bip in ((0, True), (1, False)):
                for lam in lams_34:
                    for delta, kap in dk_all:
                        M3 = build_up_expr(
                            T3["rU"][:, ri], T3["rD"][:, ri], T3["rho"][:, ri],
                            T3["1"][:, ri], T3["s"][:, ri], T3["s2"][:, ri],
                            T3["srDmU"][:, ri], T3["s2rho"][:, ri], T3["srho"][:, ri],
                            beta, delta, kap, lam, is_bipartite=is_bip,
                        )
                        cons.append(SCALE * (d @ M3) >= s)

        if use_t4:
            cons.append(SCALE * (d @ (T4["2k2_vise_rhs"] - 2 * beta * T4["2k2_vise_lhs"])) >= s)
            for ki, is_bip in enumerate(rule_is_bip):
                for lam in lams_34:
                    for delta, kap in dk_all:
                        v4 = build_up_expr(
                            T4["rU"][:, ki], T4["rD"][:, ki], T4["rho"][:, ki],
                            T4["1"][:, ki], T4["s"][:, ki], T4["s2"][:, ki],
                            T4["srDmU"][:, ki], T4["s2rho"][:, ki], T4["srho"][:, ki],
                            beta, delta, kap, lam, is_bipartite=is_bip,
                        )
                        cons.append(SCALE * (d @ v4) >= s)

        prob = cp.Problem(cp.Maximize(s), cons)
        prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9)
        return prob.value, (d.value.copy() if d.value is not None else None), time.time() - ts, prob.status

    print("=== PART 1: EXACT BISECTION (0.0245 .. 0.0250) ===", flush=True)
    lo, hi = 0.0245, 0.0250
    best_d = None
    for it in range(5):
        mid = 0.5 * (lo + hi)
        val, dv, dt, _ = solve_cfg(mid)
        proved = (val is not None and val < -1e-7)
        print(f"  iter {it}: beta={mid:.6f} -> s/1000={val/SCALE if val is not None else np.nan:+.4e} [{'PROVED' if proved else 'FEAS'}] ({dt:.1f}s)", flush=True)
        if proved:
            hi = mid
        else:
            lo = mid
            if dv is not None:
                best_d = dv
    print(f"  => BISECTION BOUND: beta <= {hi:.6f} (feasible at {lo:.6f})\n", flush=True)
    if save_dstar and best_d is not None:
        out_path = os.path.join(ROOT_DIR, "certificates", "d_star_n8_tight.json")
        with open(out_path, "w") as f:
            json.dump({"beta_sdp": lo, "n_graphs": len(best_d), "sum": float(best_d.sum()), "d_star_410": [float(x) for x in best_d]}, f, indent=2)

    print("=== PART 2: LEAVE-ONE-OUT ABLATION AT beta=0.02495 ===", flush=True)
    b_test = 0.02495
    for lbl, kw in [
        ("FULL", {}),
        ("no t4 (4-seed)", {"use_t4": False}),
        ("no t3 (3-seed)", {"use_t3": False}),
        ("no quartic", {"use_quartic": False}),
        ("no asym-E2", {"use_asym_e2": False}),
        ("no neV6-SOS", {"use_nev6_sos": False}),
    ]:
        val, _, dt, _ = solve_cfg(b_test, **kw)
        print(f"  {lbl:20s}: s/1000={val/SCALE if val is not None else np.nan:+.4e} ({dt:.1f}s)", flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description="Run N=8 SDP bisection and leave-one-out ablation.")
    ap.add_argument("--companion-solver", default=os.environ.get("ERDOS128_COMPANION_SOLVER", ""))
    ap.add_argument("--cache-dir", default=os.environ.get("ERDOS128_CACHE_DIR", ""))
    ap.add_argument("--save-dstar", action="store_true")
    args = ap.parse_args()
    main(args.companion_solver, args.cache_dir, args.save_dstar)
