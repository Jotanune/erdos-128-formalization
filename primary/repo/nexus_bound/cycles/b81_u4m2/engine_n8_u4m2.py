r"""
B81: Order-8 Fast Engine (k=0, 2, 4-inv, 6, 410 graphs) with the exact universal U_4m2 family:
  Q_{4m2}(U; m*, K_B, K_C) := E(U) + K_B*(m_U - m*)^2*e(U, V\U) + K_C*(m_U - m*)^2*E(V\U) - 4*m_U^2*beta >= 0
implemented at ALL 3 levels:
  - U2_4m2 lifted by ALL 2-flags of order 4
  - U3_4m2 lifted by ALL 3-flags of order 4
  - U4_4m2 on ALL 7 types of size 4
plus Q_asym7 lifted, Q_asym8, Q_U3asym, N(r)->V, f_r(a, b), and 4*beta <= d(v) <= 371/1000!
"""
import os
os.environ["OMP_NUM_THREADS"] = "6"
os.environ["OPENBLAS_NUM_THREADS"] = "6"
os.environ["MKL_NUM_THREADS"] = "6"

import itertools
import sys
import time
import numpy as np
import cvxpy as cp

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "b71_flag_algebra"))
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "b72_2color_n6"))
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "b76_u2_optimal_half"))
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "b77_asymm_u2"))
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "b78_order8"))
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "b79_order8_full"))
from flag_engine import (
    generate_tf_graphs, canonical_unlabeled, induced_sub_adj, subgraph_density_vec
)
from engine_2col_n6 import adj_from_edges
from phase2_uncolored_n7 import DEG_CAP
from phase1_qasym7_n7 import build_mindeg_matrices
from test_lifted_4v_n6 import build_deg_bound_matrix
from phase2_order8 import build_q_asym7_lifted_n8, build_q_u3asym_n8, blowup_uncol_n8
from engine_n8_full import (
    build_order8_with_reduced_k4, build_q_asym8_n8, build_n8_u2sym_and_n1_and_fr
)

U4M2_TRIPLES = [
    (51/100, 189/4, 19/10),
    (53/100, 57/4, 23/20),
    (14/25, 63/10, 7/10),
    (3/5, 33/10, 9/20),
    (13/20, 19/10, 3/10),
    (7/10, 5/4, 1/4),
    (39/50, 4/5, 3/20),
    (22/25, 1/2, 1/10),
]


def _u_4m2_r4_contrib(adj, U_mask, R4):
    """
    Exact O(4^2) sum over 4! = 24 perms (x, y, z1, z2) in R4 of:
      (eU, cr0, cr1, cr2, out0, out1, out2, den4m2)
    where den4m2 = 4 * sum_{24 perms} (uz1 * uz2) = 8 * nU * (nU - 1).
    """
    r4_mask = 0
    for z in R4:
        r4_mask |= (1 << z)
    nU = bin(r4_mask & U_mask).count('1')
    den4m2 = 8.0 * nU * (nU - 1) if nU >= 2 else 0.0
    eU = cr0 = cr1 = cr2 = out0 = out1 = out2 = 0.0
    for i in range(4):
        x = R4[i]
        ax = adj[x]
        ux = (U_mask >> x) & 1
        for j in range(4):
            if i == j:
                continue
            y = R4[j]
            if not ((ax >> y) & 1):
                continue
            uy = (U_mask >> y) & 1
            cU = nU - ux - uy
            if ux and uy:
                eU += 1.0  # 0.5 * 2 perms of (z1, z2)
            elif ux and not uy:
                cr0 += 2.0
                cr1 += float(cU)
                if cU == 2:
                    cr2 += 2.0
            elif not ux and not uy:
                out0 += 1.0
                out1 += 0.5 * float(cU)
                if cU == 2:
                    out2 += 1.0
    return eU, cr0, cr1, cr2, out0, out1, out2, den4m2


def build_u2_u3_u4_4m2_n8(graphs_N, triples=U4M2_TRIPLES):
    """Build exact U2_4m2 (lifted by 2-flags ord 4), U3_4m2 (lifted by 3-flags ord 4), U4_4m2 (7 types)."""
    t0 = time.time()
    N = 8
    num_G = len(graphs_N)
    all_verts = list(range(N))

    # 1. U4_4m2 (7 types of size 4)
    t4_graphs = generate_tf_graphs(4)
    t4_map = {canonical_unlabeled(a, 4): i for i, a in enumerate(t4_graphs)}
    U4 = [np.zeros((7, num_G)) for _ in range(8)]
    for g_idx, adj in enumerate(graphs_N):
        for comb in itertools.combinations(all_verts, 4):
            fid = t4_map[canonical_unlabeled(induced_sub_adj(adj, comb), 4)]
            U_mask = adj[comb[0]] | adj[comb[1]] | adj[comb[2]] | adj[comb[3]]
            R4 = [z for z in all_verts if z not in comb]
            vals = _u_4m2_r4_contrib(adj, U_mask, R4)
            for k in range(8):
                U4[k][fid, g_idx] += vals[k]
    U4 = [a / (70.0 * 24.0) for a in U4]

    # 2. U3_4m2 lifted by 3-flags of order 4
    U3 = [np.zeros((12, num_G)) for _ in range(8)]
    for g_idx, adj in enumerate(graphs_N):
        for comb in itertools.combinations(all_verts, 3):
            u, v, w = comb
            ne = ((adj[u] >> v) & 1) + ((adj[u] >> w) & 1) + ((adj[v] >> w) & 1)
            U_mask = adj[u] | adj[v] | adj[w]
            rem5 = [z for z in all_verts if z not in comb]
            for extra in rem5:
                dw = ((adj[u] >> extra) & 1) + ((adj[v] >> extra) & 1) + ((adj[w] >> extra) & 1)
                fid = ne * 4 + dw
                R4 = [z for z in rem5 if z != extra]
                vals = _u_4m2_r4_contrib(adj, U_mask, R4)
                for k in range(8):
                    U3[k][fid, g_idx] += vals[k]
    keep3 = np.any(U3[7] != 0, axis=1)
    U3 = [a[keep3] / (56.0 * 5.0 * 24.0) for a in U3]

    # 3. U2_4m2 lifted by 2-flags of order 4
    f24_map = {}
    for e_uv in (0, 1):
        for e_ww in (0, 1):
            for d1 in range(3):
                for d2 in range(d1, 3):
                    f24_map[(e_uv, e_ww, d1, d2)] = len(f24_map)
    nf24 = len(f24_map)
    U2 = [np.zeros((nf24, num_G)) for _ in range(8)]
    for g_idx, adj in enumerate(graphs_N):
        for u, v in itertools.combinations(all_verts, 2):
            e_uv = (adj[u] >> v) & 1
            U_mask = adj[u] | adj[v]
            rem6 = [z for z in all_verts if z != u and z != v]
            for w1, w2 in itertools.combinations(rem6, 2):
                e_ww = (adj[w1] >> w2) & 1
                d1 = ((adj[u] >> w1) & 1) + ((adj[v] >> w1) & 1)
                d2 = ((adj[u] >> w2) & 1) + ((adj[v] >> w2) & 1)
                if d1 > d2:
                    d1, d2 = d2, d1
                fid = f24_map[(e_uv, e_ww, d1, d2)]
                R4 = [z for z in rem6 if z != w1 and z != w2]
                vals = _u_4m2_r4_contrib(adj, U_mask, R4)
                for k in range(8):
                    U2[k][fid, g_idx] += vals[k]
    keep2 = np.any(U2[7] != 0, axis=1)
    U2 = [a[keep2] / (28.0 * 15.0 * 24.0) for a in U2]

    def assemble(arrs):
        eU, cr0, cr1, cr2, out0, out1, out2, den = arrs
        Al, Bl = [], []
        for m_st, kb, kc in triples:
            A_r = (
                eU
                + kb * (cr2 - 2.0 * m_st * cr1 + (m_st * m_st) * cr0)
                + kc * (out2 - 2.0 * m_st * out1 + (m_st * m_st) * out0)
            )
            Al.append(A_r)
            Bl.append(den)
        return np.vstack(Al), np.vstack(Bl)

    A_u2, B_u2 = assemble(U2)
    A_u3, B_u3 = assemble(U3)
    A_u4, B_u4 = assemble(U4)
    print(f"  Built U2_4m2 ({A_u2.shape[0]}r), U3_4m2 ({A_u3.shape[0]}r), U4_4m2 ({A_u4.shape[0]}r) ({time.time()-t0:.2f}s)", flush=True)
    return (A_u2, B_u2), (A_u3, B_u3), (A_u4, B_u4)


def graph_edges_str(adj, n=8):
    edges = [(i, j) for i in range(n) for j in range(i + 1, n) if (adj[i] >> j) & 1]
    degs = sorted([bin(adj[i]).count('1') for i in range(n)], reverse=True)
    return len(edges), degs, edges


def main():
    t0 = time.time()
    graphs_N, types_data = build_order8_with_reduced_k4()
    num_G = len(graphs_N)

    (A_u2, B_u2), (A_u3, B_u3), (A_u4, B_u4) = build_u2_u3_u4_4m2_n8(graphs_N)
    A_q7, B_q7 = build_q_asym7_lifted_n8(graphs_N)
    A_q8, B_q8 = build_q_asym8_n8(graphs_N)
    A_u3a, B_u3a = build_q_u3asym_n8(graphs_N)
    ab_univ = [(1.0, 2.0), (1.0, 2.5), (0.95, 2.3), (0.90, 2.1), (0.85, 1.8), (0.75, 1.3)]
    A_fr, B_fr = build_n8_u2sym_and_n1_and_fr(graphs_N, ab_univ)
    A_md, B_md = build_mindeg_matrices(graphs_N, 8)
    L_deg = build_deg_bound_matrix(graphs_N, 8, DEG_CAP)

    # Mandatory Validation on witnesses
    print("\n=== Mandatory Validation of B81 U_4m2 (Order 8) ===", flush=True)
    c5_iso = adj_from_edges(6, [(0,1),(1,2),(2,3),(3,4),(4,0)])
    w_c5_90 = [0.18]*5 + [0.10]
    w_c5_75 = [0.15]*5 + [0.25]  # rho = 0.225, beta = 0.01125
    c7 = adj_from_edges(7, [(i, (i+1)%7) for i in range(7)])
    q3 = adj_from_edges(8, [(u, v) for u in range(8) for v in range(u+1, 8) if bin(u ^ v).count('1') == 1])
    A_chk = np.vstack([A_u2, A_u3, A_u4, A_q7, A_q8, A_u3a, A_fr])
    B_chk = np.vstack([B_u2, B_u3, B_u4, B_q7, B_q8, B_u3a, B_fr])
    for name, adj, w, beta_r in [("C5_90", c5_iso, w_c5_90, 0.0162), ("C5_75", c5_iso, w_c5_75, 0.01125), ("C_7", c7, [1/7]*7, 1/98), ("Q_3", q3, [0.125]*8, 0.0)]:
        xv = blowup_uncol_n8(adj, w, graphs_N)
        Av = A_chk @ xv; Bv = B_chk @ xv
        min_sl = float(np.min(Av - beta_r * Bv))
        u4v = A_u4 @ xv; u4b = B_u4 @ xv
        u4_ub = float(np.min(u4v[u4b > 1e-6] / u4b[u4b > 1e-6]))
        u2v = A_u2 @ xv; u2b = B_u2 @ xv
        u2_ub = float(np.min(u2v[u2b > 1e-6] / u2b[u2b > 1e-6]))
        print(f"  {name:6s}: beta_real={beta_r:.6f}, min_slack={min_sl:+.2e}, U2_4m2_UB={u2_ub:.5f}, U4_4m2_UB={u4_ub:.5f}", flush=True)
        assert min_sl >= -1e-11, f"{name} FAILED B81 validation!"
    print("  ALL B81 WITNESSES PASSED!", flush=True)

    families = {
        'U2_4m2': (A_u2, B_u2), 'U3_4m2': (A_u3, B_u3), 'U4_4m2': (A_u4, B_u4),
        'Q_asym7': (A_q7, B_q7), 'Q_asym8': (A_q8, B_q8), 'Q_U3asym': (A_u3a, B_u3a),
        'N1_fr': (A_fr, B_fr),
    }
    A_all = np.vstack([A_u2, A_u3, A_u4, A_q7, A_q8, A_u3a, A_fr, A_md])
    B_all = np.vstack([B_u2, B_u3, B_u4, B_q7, B_q8, B_u3a, B_fr, B_md])

    # Band constraints H in M_6 (38 graphs)
    graphs_6 = generate_tf_graphs(6)
    band_data = []
    for h_adj in graphs_6:
        h_canon = canonical_unlabeled(h_adj, 6)
        p_H = np.array([float(v) for v in subgraph_density_vec(graphs_N, 8, h_adj, 6)])
        p_K2_H = np.zeros(num_G)
        for g_idx, g_adj in enumerate(graphs_N):
            cnt = 0
            for u in range(8):
                for v in range(u + 1, 8):
                    if (g_adj[u] >> v) & 1:
                        rem = [z for z in range(8) if z != u and z != v]
                        if canonical_unlabeled(induced_sub_adj(g_adj, rem), 6) == h_canon:
                            cnt += 1
            p_K2_H[g_idx] = cnt / 28.0
        band_data.append((p_H, p_K2_H))

    v_rho = np.array([float(v) for v in subgraph_density_vec(graphs_N, 8, adj_from_edges(2, [(0,1)]), 2)])
    v_p3 = np.array([float(v) for v in subgraph_density_vec(graphs_N, 8, adj_from_edges(3, [(0,1),(1,2)]), 3)])
    v_c4 = np.array([float(v) for v in subgraph_density_vec(graphs_N, 8, adj_from_edges(4, [(0,1),(1,2),(2,3),(3,0)]), 4)])
    v_c5 = np.array([float(v) for v in subgraph_density_vec(graphs_N, 8, adj_from_edges(5, [(0,1),(1,2),(2,3),(3,4),(4,0)]), 5)])
    v_k23 = np.array([float(v) for v in subgraph_density_vec(graphs_N, 8, adj_from_edges(5, [(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)]), 5)])
    print(f"B81 setup complete in {time.time()-t0:.2f}s (total rows: {A_all.shape[0]})", flush=True)

    # Priority sweep: [0.360, 0.371], [0.350, 0.371], then BCL window [0.2486, 0.3197] in 3 subbands, then [0.325, 0.350] and [0.192, 0.2486]
    bands = [
        (0.3600, 0.3710),
        (0.3500, 0.3710),
        (0.3000, 0.3197),
        (0.2750, 0.3000),
        (0.2486, 0.2750),
        (0.3250, 0.3500),
        (0.1920, 0.2486),
    ]
    print("\n=== B81: Fast Order-8 (k=0,2,4-inv,6) + Exact U_4m2 (U2/U3/U4) + Q_asym7/8 + Q_U3asym ===", flush=True)
    for rlo, rhi in bands:
        ts = time.time()
        lo, hi = 0.018, 0.032
        last_x = None
        for _ in range(6):
            mid = 0.5 * (lo + hi)
            x = cp.Variable(num_G, nonneg=True)
            s = cp.Variable()
            cons = [cp.sum(x) == 1.0, L_deg @ x >= 0, (A_all - mid * B_all) @ x >= s]
            for td in types_data:
                nf = td['n_flags']
                M_flat = td['counts'].reshape(num_G, nf * nf).T / float(td['denom'])
                cons.append(cp.reshape(M_flat @ x, (nf, nf), order='C') >> 0)
            for p_H, p_K2_H in band_data:
                cons.append((p_K2_H - rlo * p_H) @ x >= 0)
                cons.append((rhi * p_H - p_K2_H) @ x >= 0)
            prob = cp.Problem(cp.Maximize(s), cons)
            prob.solve(solver=cp.CLARABEL, time_limit=180.0)
            if prob.value is not None and prob.value < -1e-7:
                hi = mid
            else:
                lo = mid
                if x.value is not None:
                    last_x = x.value.copy()
        print(f"  B81 N=8 Band rho=[{rlo:.4f},{rhi:.4f}]: max beta in [{lo:.5f}, {hi:.5f}] (gap vs 0.02400={0.024-hi:+.5f}) ({time.time()-ts:.1f}s)", flush=True)
        if last_x is not None and hi >= 0.02400:
            rho = float(v_rho @ last_x); p3 = float(v_p3 @ last_x)
            var_d = p3 / 3.0 - rho * rho
            fam_str = []
            for fn, (Af, Bf) in families.items():
                av = Af @ last_x; bv = Bf @ last_x
                m = bv > 1e-6
                fam_str.append(f"{fn}={np.min(av[m]/bv[m]):.5f}" if np.any(m) else f"{fn}=n/a")
            print(f"    PRIMAL: rho={rho:.4f}, d(P3)={p3:.4f}, d(C4)={v_c4@last_x:.4f}, d(C5)={v_c5@last_x:.4f}, d(K2,3)={v_k23@last_x:.4f}, Var(d)={var_d:.5f}", flush=True)
            print(f"    FAMILIES: {', '.join(fam_str)}", flush=True)
            top5 = np.argsort(last_x)[::-1][:5]
            print("    TOP-5 GRAPHS:", flush=True)
            for gi in top5:
                ne, degs, edges = graph_edges_str(graphs_N[gi])
                print(f"      G#{gi:3d} w={last_x[gi]:.4f} |E|={ne:2d} degs={degs} edges={edges}", flush=True)


if __name__ == "__main__":
    main()
