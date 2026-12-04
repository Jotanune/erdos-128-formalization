"""
Standalone Empirical N=8 Seeded Universal-Partition Saturation Analysis on d*_8.

Reproduces Observation 6.1 in the manuscript from the archived tight boundary
dual pseudographon `certificates/d_star_n8_tight.json` (extracted at beta = 0.024813):
  1. Computes the structural profile of d*_8 (edge density rho, degree variance,
     and induced 4-/5-vertex densities p(2K2), p(C4), p(C5)).
  2. Across ALL 3-seed types (I3, K2+K1, P3) and ALL 4-seed types
     (I4, 2K2, C4, K2+2K1, P4, P3+K1, K13), runs:
       (a) 100% EXHAUSTIVE Boolean subset enumeration over all 2^{|P(tau)\\{0}|} - 1
           nonempty subsets of nonzero attachment patterns (vectorized in NumPy), and
       (b) 15-restart L-BFGS-B local continuous optimization over fractional weightings
           w in [0, 1]^{|P(tau)|} (seed 999; trial 0 initialized at the Boolean optimum).

Dependencies: Python stdlib + numpy + scipy (no external scratch paths).
"""
import itertools
import json
import os
import sys
import time
import numpy as np
from scipy.optimize import minimize

ROOT_DIR = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT_DIR, "verify"))
from verify_zero_float import gen_tf_graphs_up_to, canon_graph


TYPE_NAMES = {
    (3, 0): "I3",
    (3, 1): "K2+K1",
    (3, 2): "P3",
    (4, 0): "I4",
    (4, 1): "2K2",
    (4, 2): "C4",
    (4, 3): "K2+2K1",
    (4, 4): "P4",
    (4, 5): "P3+K1",
    (4, 6): "K1,3",
}

DK_VERTICES = ((0.0, 0.0), (0.0, 0.5), (0.5, 0.0), (-0.5, 0.0))
LAM_GRID = np.array([0.02, 0.04, 0.07, 0.11, 0.16, 0.23, 0.33, 0.50, 0.80], dtype=np.float64)


def compute_structural_profile(all_g, d_vec):
    """Exact edge density, degree variance, and induced 4-/5-vertex densities of d_vec."""
    _, adjs8 = all_g[8]
    keys4, _ = all_g[4]
    keys5, _ = all_g[5]
    k4_map = {k: i for i, k in enumerate(keys4)}
    k5_map = {k: i for i, k in enumerate(keys5)}

    # Identify canonical indices for 2K2 (ti=1), C4 (ti=2), and C5
    c5 = [[0] * 5 for _ in range(5)]
    for i in range(5):
        c5[i][(i + 1) % 5] = c5[(i + 1) % 5][i] = 1
    c5_idx = k5_map[canon_graph(5, c5)]

    rho = 0.0
    p_p3_rooted = 0.0  # E[deg(v)^2] = E[1_{v~u1, v~u2}] over distinct u1, u2
    p4 = np.zeros(len(keys4), dtype=np.float64)
    p5 = np.zeros(len(keys5), dtype=np.float64)

    for h, A in enumerate(adjs8):
        wh = float(d_vec[h])
        if wh < 1e-14:
            continue
        # Edge density
        edges = sum(A[i][j] for i in range(8) for j in range(8))
        rho += wh * (edges / 56.0)
        # E[d(v)^2] from 3-vertex stars
        s2 = 0
        for v in range(8):
            dv = sum(A[v])
            s2 += dv * (dv - 1)
        p_p3_rooted += wh * (s2 / (8.0 * 7.0 * 6.0))
        # 4-vertex induced densities
        for comb in itertools.combinations(range(8), 4):
            sub = [[A[comb[i]][comb[j]] for j in range(4)] for i in range(4)]
            p4[k4_map[canon_graph(4, sub)]] += wh / 70.0
        # 5-vertex induced densities
        for comb in itertools.combinations(range(8), 5):
            sub = [[A[comb[i]][comb[j]] for j in range(5)] for i in range(5)]
            p5[k5_map[canon_graph(5, sub)]] += wh / 56.0

    var_deg = p_p3_rooted - rho * rho
    return {
        "rho": rho,
        "var_deg": var_deg,
        "p_2K2": float(p4[1]),
        "p_C4": float(p4[2]),
        "p_C5": float(p5[c5_idx]),
    }


def build_hist_for_type(all_g, d_vec, t_sz, seed_ti):
    """Exact pattern histograms H_all[pz1, pz2] and H_edge[py1, py2, pz1, pz2] on d_vec."""
    _, adjs8 = all_g[8]
    ta = all_g[t_sz][1][seed_ti]
    ta_mask = 0
    bit = 0
    for a in range(t_sz):
        for b in range(a + 1, t_sz):
            if ta[a][b]:
                ta_mask |= 1 << bit
            bit += 1
    P = 1 << t_sz
    vp = []
    p2i = [-1] * P
    for p in range(P):
        ok = True
        for a in range(t_sz):
            if (p >> a) & 1:
                for b in range(a + 1, t_sz):
                    if ((p >> b) & 1) and ta[a][b]:
                        ok = False
        if ok:
            p2i[p] = len(vp)
            vp.append(p)
    nv = len(vp)
    H_all = np.zeros((nv, nv), dtype=np.float64)
    H_edge = np.zeros((nv, nv, nv, nv), dtype=np.float64)

    rem_sz = 8 - t_sz
    pair_to_z = []
    for i1 in range(rem_sz):
        for i2 in range(rem_sz):
            if i2 == i1:
                continue
            zs = [
                (j1, j2)
                for j1 in range(rem_sz)
                if j1 != i1 and j1 != i2
                for j2 in range(rem_sz)
                if j2 != i1 and j2 != i2 and j2 != j1
            ]
            pair_to_z.append((i1, i2, zs))
    denom = float(rem_sz * (rem_sz - 1) * (rem_sz - 2) * (rem_sz - 3))

    for h, A in enumerate(adjs8):
        wh = float(d_vec[h])
        if wh < 1e-10:
            continue
        fac = wh / denom
        for tup in itertools.permutations(range(8), t_sz):
            ok = True
            bit = 0
            for a in range(t_sz):
                Aa = A[tup[a]]
                for b in range(a + 1, t_sz):
                    if Aa[tup[b]] != ((ta_mask >> bit) & 1):
                        ok = False
                        break
                    bit += 1
                if not ok:
                    break
            if not ok:
                continue
            rem = [v for v in range(8) if v not in tup]
            pi = []
            for v in rem:
                p = 0
                Av = A[v]
                for a in range(t_sz):
                    if Av[tup[a]]:
                        p |= 1 << a
                pi.append(p2i[p])
            for i1, i2, zs in pair_to_z:
                is_e = A[rem[i1]][rem[i2]]
                p1, p2 = pi[i1], pi[i2]
                for j1, j2 in zs:
                    q1, q2 = pi[j1], pi[j2]
                    H_all[q1, q2] += fac
                    if is_e:
                        H_edge[p1, p2, q1, q2] += fac
    return vp, H_all, H_edge


def eval_batch_up(U_batch, Ha, He_zz, He_yy, He_yy_z, rho):
    """Vectorized Universal-Partition bound across a batch U_batch of shape (K, nv) in [0, 1]."""
    D_batch = 1.0 - U_batch
    S_batch = 1.0 - 2.0 * U_batch
    s2 = np.einsum("ki,ij,kj->k", S_batch, Ha, S_batch)
    s2rho = np.einsum("ki,ij,kj->k", S_batch, He_zz, S_batch)
    srho = S_batch @ He_zz.sum(axis=1)
    rU = np.einsum("ki,ij,kj->k", U_batch, He_yy, U_batch)
    rD = np.einsum("ki,ij,kj->k", D_batch, He_yy, D_batch)
    # srDmU[k] = sum_{i,j,l} (D[k,i]*D[k,j] - U[k,i]*U[k,j]) * S[k,l] * He_yy_z[i,j,l]
    M_z = np.tensordot(S_batch, He_yy_z, axes=([1], [2]))  # (K, nv, nv)
    srDmU = np.einsum("ki,kij,kj->k", D_batch, M_z, D_batch) - np.einsum("ki,kij,kj->k", U_batch, M_z, U_batch)

    best_b = np.ones(len(U_batch), dtype=np.float64)
    for delta, kap in DK_VERTICES:
        alpha = 0.5 + delta
        base_rhs = alpha * rD + (1.0 - alpha) * rU + kap * srDmU - kap * s2rho - delta * srho
        for lam in LAM_GRID:
            num = base_rhs + 0.25 * (s2rho / lam + lam * rho)
            den = 2.0 * (1.0 + s2) + 2.0 * (s2 / lam + lam)
            b = num / den
            best_b = np.minimum(best_b, b)
    return best_b


def eval_single_frac(w, Ha, He_zz, He_yy, He_yy_z, rho):
    """Single-vector Universal-Partition bound for L-BFGS-B optimization."""
    u = np.clip(w, 0.0, 1.0)
    d = 1.0 - u
    s = 1.0 - 2.0 * u
    s2 = float(s @ Ha @ s)
    s2rho = float(s @ He_zz @ s)
    srho = float(s @ He_zz.sum(axis=1))
    rU = float(u @ He_yy @ u)
    rD = float(d @ He_yy @ d)
    M_z = np.tensordot(He_yy_z, s, axes=([2], [0]))
    srDmU = float(d @ M_z @ d - u @ M_z @ u)

    best_b = 1.0
    best_cfg = None
    for delta, kap in DK_VERTICES:
        alpha = 0.5 + delta
        base_rhs = alpha * rD + (1.0 - alpha) * rU + kap * srDmU - kap * s2rho - delta * srho
        for lam in LAM_GRID:
            num = base_rhs + 0.25 * (s2rho / lam + lam * rho)
            den = 2.0 * (1.0 + s2) + 2.0 * (s2 / lam + lam)
            b = num / den
            if b < best_b:
                best_b = b
                best_cfg = (delta, kap, float(lam))
    return best_b, best_cfg


def main():
    t0 = time.time()
    d_path = os.path.join(ROOT_DIR, "certificates", "d_star_n8_tight.json")
    with open(d_path, "r") as f:
        meta = json.load(f)
    d_vec = np.array(meta["d_star_410"], dtype=np.float64)
    assert len(d_vec) == 410 and abs(d_vec.sum() - 1.0) < 1e-6

    all_g = gen_tf_graphs_up_to(8)
    prof = compute_structural_profile(all_g, d_vec)
    print(f"=== STRUCTURAL PROFILE OF d*_8 (beta_sdp = {meta['beta_sdp']:.6f}) ===", flush=True)
    print(
        f"  rho = {prof['rho']:.6f}, Var(d) = {prof['var_deg']:.6e}, "
        f"p(2K2) = {prof['p_2K2']:.6f}, p(C4) = {prof['p_C4']:.6f}, p(C5) = {prof['p_C5']:.6f}\n",
        flush=True,
    )

    print("=== EXHAUSTIVE BOOLEAN + 15-RESTART L-BFGS-B CONTINUOUS SATURATION SCAN ===", flush=True)
    rng = np.random.default_rng(999)
    global_bool_min = (1.0, "")
    global_frac_min = (1.0, "")

    for t_sz in (3, 4):
        for ti in range(len(all_g[t_sz][1])):
            tname = TYPE_NAMES[(t_sz, ti)]
            vp, Ha_raw, He_raw = build_hist_for_type(all_g, d_vec, t_sz, ti)
            wt = float(Ha_raw.sum())
            if wt < 1e-12:
                continue
            Ha = Ha_raw / wt
            He = He_raw / wt
            He_zz = He.sum(axis=(0, 1))
            He_yy = He.sum(axis=(2, 3))
            He_yy_z = 0.5 * (He.sum(axis=3) + He.sum(axis=2))
            rho = float(He_zz.sum())
            nv = len(vp)
            other_idx = [i for i, p in enumerate(vp) if p != 0]
            n_other = len(other_idx)
            n_masks = (1 << n_other) - 1

            # (a) 100% EXHAUSTIVE Boolean scan over all 2^{n_other} - 1 subsets (chunked)
            best_bool_b = 1.0
            best_bool_bits = 1
            chunk = 4096
            for start in range(1, n_masks + 1, chunk):
                end = min(start + chunk, n_masks + 1)
                sub_arr = np.arange(start, end, dtype=np.int32)
                U_batch = np.zeros((len(sub_arr), nv), dtype=np.float64)
                for bit_pos, col_idx in enumerate(other_idx):
                    U_batch[:, col_idx] = ((sub_arr >> bit_pos) & 1).astype(np.float64)
                bs = eval_batch_up(U_batch, Ha, He_zz, He_yy, He_yy_z, rho)
                j = int(np.argmin(bs))
                if float(bs[j]) < best_bool_b:
                    best_bool_b = float(bs[j])
                    best_bool_bits = int(sub_arr[j])

            best_bool_pats = [vp[other_idx[b]] for b in range(n_other) if (best_bool_bits >> b) & 1]
            w_bool = np.zeros(nv, dtype=np.float64)
            for b in range(n_other):
                if (best_bool_bits >> b) & 1:
                    w_bool[other_idx[b]] = 1.0

            # (b) 15-restart L-BFGS-B local continuous fractional optimization
            best_frac_b = 1.0
            for trial in range(15):
                w0 = w_bool.copy() if trial == 0 else rng.uniform(0.0, 1.0, size=nv)
                opt = minimize(
                    lambda x: eval_single_frac(x, Ha, He_zz, He_yy, He_yy_z, rho)[0],
                    w0,
                    method="L-BFGS-B",
                    bounds=[(0.0, 1.0)] * nv,
                    options={"maxiter": 60},
                )
                b_val, _ = eval_single_frac(opt.x, Ha, He_zz, He_yy, He_yy_z, rho)
                if b_val < best_frac_b:
                    best_frac_b = b_val

            if best_bool_b < global_bool_min[0]:
                global_bool_min = (best_bool_b, tname)
            if best_frac_b < global_frac_min[0]:
                global_frac_min = (best_frac_b, tname)
            print(
                f"  t{t_sz}_{ti} ({tname:6s}, |P|={nv:2d}, {n_masks:5d} bools): "
                f"bool_min={best_bool_b:.6f} pats={best_bool_pats} | frac_min={best_frac_b:.6f}",
                flush=True,
            )

    print(
        f"\nGlobal exhaustive Boolean min: {global_bool_min[0]:.6f} ({global_bool_min[1]}) | "
        f"15-restart L-BFGS-B min: {global_frac_min[0]:.6f} ({global_frac_min[1]}) "
        f"[{time.time() - t0:.1f}s]",
        flush=True,
    )


if __name__ == "__main__":
    main()
