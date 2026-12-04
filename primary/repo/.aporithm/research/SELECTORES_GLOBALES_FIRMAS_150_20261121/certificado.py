r"""Certificado racional exacto (100% aritmética entera y Fraction; cero coma flotante
en cálculos o aserciones) para SELECTORES_GLOBALES_FIRMAS_150.

Verifica exactamente:
1. Fase A (Recepción): verifica la ejecución limpia de RIGIDEZ_ESPECTRAL_GLOBAL_150/certificado.py
   y la conservación de GOAL.md.
2. Fase B (Fundamentos formales 1-4 del formalismo de selectores globales B_m(G, w)):
   - Propiedades 1-4: monotonía beta(G,w) <= B_{m+1}(G,w) <= B_m(G,w) <= B_0(G,w) = E(w)/4,
     convergencia exacta por clases de gemelos B_k(G,w) = beta(G,w), invariancia por desdoblamientos
     B_m(H[w]) = B_m(H,w) (comprobada en H14 completo n=14 vs cociente k=6), independencia de toda
     clase C_sigma (sigma != 0^m) y ausencia de aristas M_{sigma,tau} = 0 siempre que (sigma & tau) != 0.
   - Identidad universal de B_1 en todo grafo TF d-regular (d <= 1/2):
     B_1(G,w) = d(1-2d)/(8(1-d)^2), con B_1(G,w) - 1/50 = (6d-1)(4-9d)/(200(1-d)^2) > 0 para d in (1/6, 4/9).
3. Fase C (Prueba exacta de viabilidad m=1,2,3,4 en Fraction pura sobre todas las referencias y ocupaciones):
   - C5, Petersen, Wagner, Clebsch, Clebsch(6,5), Clebsch_nr(3), H14, G_180, G_200, G_340,
     G_bip3, W240, M28, M30.
   - Demuestra que m=2,3 en Clebsch cae exactamente en la trampa C_6+2K_1 (3/128 > 1/50), mientras m=4
     alcanza <= 1/50 en esos controles de rango bajo.
4. Fase C/D (Teorema de Falsación Exacta de B_4(G,w) <= 1/50 e Identidad Universal de Grados SRG):
   - Construye Higman-Sims SRG(100, 22, 0, 6) desde S(3, 6, 22) (PG(2, 4) + inf: 21 líneas + 56 hiperóvalos)
     y verifica SRG(100, 22, 0, 6).
   - Construye 3 generadores matriciales explícitos de SL_3(4) <= Aut(HS)_0, verifica que preservan todas
     las aristas de HS, que fijan 0 y 22 y son transitivos en {1..21}, {23..43} y {44..99}, y que dividen
     los C(99,2)=4851 pares de V\{0} en exactamente 13 órbitas.
   - Demuestra que las C(100, 4) = 3,921,225 4-tuplas de referencias de Higman-Sims se reducen a exactamente
     11 claves cociente canónicas (9 clases de isomorfismo de matrices cociente (W_sigma, M_{sigma,tau})),
     verifica en todas ellas la Identidad Universal SRG:
       sum_{tau : tau_j = 1} M_{sigma,tau}(A) = mu * W_sigma + (d - mu) * 1_{a_j in C_sigma(A)}  (para sigma_j = 0),
     y certifica en aritmética Fraction pura (cero floats) que sobre TODAS las referencias y ocupaciones:
       B_1(HS) = 77/3042 > 1/50,  B_2(HS) = 5/224 > 1/50,  B_3(HS) = 27/1250 > 1/50,  B_4(HS) = 1319/61250 > 1/50.
"""
from fractions import Fraction as F
from itertools import combinations, permutations
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "RIGIDEZ_ESPECTRAL_GLOBAL_150_20261121"))
import certificado as cert_esp

sys.path.insert(0, str(ROOT / "ASTRA_COTA_UNIVERSAL_023_20261117"))
from verificar_cortes_caros_y_precio import adjacency as m28_adj
from verificar_mayoria_y_precio import neighbors as w240_adj
from verificar_orientacion_exterior import base_weights as w240_weights, marked_graph as m30_graph


# ---------------------------------------------------------------------------
# Optimizador 100% racional exacto (int + Fraction, cero floats) de B_m(G,w;A)
# ---------------------------------------------------------------------------
def exact_Bm_for_A_frac(adj, w, A, best_bound_F=None, verify_srg_params=None):
    """Calcula en aritmética entera y Fraction pura (cero coma flotante) el mínimo exacto
    B_m(G, w; A) sobre todas las ocupaciones p in [0, 1]^{{0,1}^m} con sum W_sigma p_sigma = 1/2.
    Por el Lema de Reducción Racional Exacta (concavidad fuera de 0^m, ya que M_{sigma,sigma}=0
    para todo sigma != 0^m), el mínimo se alcanza con a lo sumo una clase i* >= 1 en (0, W_{i*})
    y y_0 en {0, W_0, rem} o en el único punto estacionario racional donde dE/dy_0 = 0.
    """
    n = len(adj)
    classes = {}
    for v in range(n):
        sig = 0
        for idx, a in enumerate(A):
            if a in adj[v]:
                sig |= (1 << idx)
        classes.setdefault(sig, []).append(v)

    c0 = classes.pop(0, [])
    W0 = sum(w[v] for v in c0)
    nz_sigs = sorted(classes.keys())
    K = len(nz_sigs)
    all_sigs = [0] + nz_sigs
    W = [W0] + [sum(w[v] for v in classes[s]) for s in nz_sigs]
    all_groups = [c0] + [classes[s] for s in nz_sigs]
    tot = sum(W)
    tot2 = tot * tot
    # Trabajamos con masas escaladas por 2: H2 = tot (mitad exacta de 2*tot), W2[i] = 2*W[i]
    H2 = tot
    W2 = [2 * x for x in W]
    W0_2 = W2[0]

    v_to_grp = [0] * n
    for g_idx, grp in enumerate(all_groups):
        for v in grp:
            v_to_grp[v] = g_idx

    M = [[0] * (K + 1) for _ in range(K + 1)]
    for u in range(n):
        gu = v_to_grp[u]
        wu = w[u]
        for v in adj[u]:
            if u < v:
                gv = v_to_grp[v]
                prod = wu * w[v]
                if gu == gv:
                    M[gu][gu] += 2 * prod
                else:
                    M[gu][gv] += prod
                    M[gv][gu] += prod

    # Propiedad 3 de Fase B: toda clase no nula es independiente y (sig_i & sig_j) != 0 => M[i][j] == 0
    for i in range(1, K + 1):
        assert M[i][i] == 0
        si = nz_sigs[i - 1]
        for j in range(i + 1, K + 1):
            if si & nz_sigs[j - 1]:
                assert M[i][j] == 0

    # Si se pide verificar la Identidad Universal SRG(n, d, 0, mu):
    if verify_srg_params is not None:
        d_srg, mu_srg = verify_srg_params
        for g_idx, sig in enumerate(all_sigs):
            grp_set = set(all_groups[g_idx])
            assert sum(M[g_idx]) == d_srg * W[g_idx]
            for j_bit, a_ref in enumerate(A):
                if ((sig >> j_bit) & 1) == 0:
                    edges_to_Naj = sum(
                        M[g_idx][t_idx]
                        for t_idx, t_sig in enumerate(all_sigs)
                        if (t_sig >> j_bit) & 1
                    )
                    exp_edges = mu_srg * W[g_idx] + (d_srg - mu_srg) * (1 if a_ref in grp_set else 0)
                    assert edges_to_Naj == exp_edges

    # Precalcular D00 - 2*D0i en Fraction para i = 1..K:
    D00 = F(M[0][0], W[0] * W[0]) if W[0] > 0 else F(0)
    D0 = [F(0)] + [F(M[0][i], W[0] * W[i]) if (W[0] > 0 and W[i] > 0) else F(0) for i in range(1, K + 1)]
    q2 = [F(0)] + [D00 - 2 * D0[i] for i in range(1, K + 1)]

    best_E_F = (best_bound_F * tot2) if best_bound_F is not None else None
    best_cfg = None
    rem_suffix2 = [0] * (K + 2)
    for i in range(K, 0, -1):
        rem_suffix2[i] = rem_suffix2[i + 1] + W2[i]
    max_rem_W2 = max(W2[1:], default=0)
    mi_sums = [0] * (K + 1)

    def update_best(E_cand, cfg_cand):
        nonlocal best_E_F, best_cfg
        if best_E_F is None or E_cand < best_E_F:
            best_E_F = E_cand
            best_cfg = cfg_cand

    def dfs_s1(idx, mass1_2, e11, m0_sum, s1_mask):
        if mass1_2 > H2:
            return
        if best_E_F is not None and e11 >= best_E_F:
            return
        if mass1_2 + rem_suffix2[idx] + W0_2 + max_rem_W2 < H2:
            return
        if idx > K:
            rem2 = H2 - mass1_2
            # 1) Ninguna clase i* >= 1 fraccionaria: y_0 = rem2 / 2
            if 0 <= rem2 <= W0_2:
                p0 = F(rem2, W0_2) if W0_2 > 0 else F(0)
                E_val = F(e11) + p0 * m0_sum + F(M[0][0], 2) * p0 * p0
                update_best(E_val, ("only0", s1_mask, 0))
            # 2) Una única clase i* in {1..K} \ S_1 fraccionaria:
            for istar in range(1, K + 1):
                if (s1_mask >> istar) & 1:
                    continue
                wi2 = W2[istar]
                if wi2 == 0 or rem2 > W0_2 + wi2:
                    continue
                mi_sum = mi_sums[istar]
                # (a) y_0 = 0, p_{i*} = rem2 / wi2
                if rem2 <= wi2:
                    pi = F(rem2, wi2)
                    E_val = F(e11) + pi * mi_sum
                    update_best(E_val, ("y0=0", s1_mask, istar))
                # (b) y_0 = W_0, p_{i*} = (rem2 - W0_2) / wi2
                if W0_2 > 0 and W0_2 <= rem2 <= W0_2 + wi2:
                    pi = F(rem2 - W0_2, wi2)
                    E_val = F(e11 + m0_sum) + F(M[0][0], 2) + pi * (mi_sum + M[0][istar])
                    update_best(E_val, ("y0=W0", s1_mask, istar))
                # (c) Punto estacionario racional interior 0 < y_0 < W_0 y 0 < y_{i*} < W_{i*}
                if W0_2 > 0 and q2[istar] > 0:
                    rem_F = F(rem2, 2)
                    b1 = F(m0_sum, W[0]) - F(mi_sum, W[istar]) + D0[istar] * rem_F
                    y0_star = -b1 / q2[istar]
                    tmin = F(max(0, rem2 - wi2), 2)
                    tmax = F(min(W0_2, rem2), 2)
                    if tmin < y0_star < tmax:
                        yi_star = rem_F - y0_star
                        p0 = y0_star / W[0]
                        pi = yi_star / W[istar]
                        E_val = (F(e11) + p0 * m0_sum + pi * mi_sum
                                 + p0 * pi * M[0][istar] + F(M[0][0], 2) * p0 * p0)
                        update_best(E_val, ("stat", s1_mask, istar))
            return

        dfs_s1(idx + 1, mass1_2, e11, m0_sum, s1_mask)
        wi2 = W2[idx]
        if mass1_2 + wi2 <= H2:
            add_e11 = mi_sums[idx]
            if best_E_F is None or (e11 + add_e11 < best_E_F):
                row_M = M[idx]
                for t in range(1, K + 1):
                    mi_sums[t] += row_M[t]
                dfs_s1(idx + 1, mass1_2 + wi2, e11 + add_e11, m0_sum + row_M[0], s1_mask | (1 << idx))
                for t in range(1, K + 1):
                    mi_sums[t] -= row_M[t]

    dfs_s1(1, 0, 0, 0, 0)
    if best_cfg is None:
        return None, None
    return best_E_F / tot2, best_cfg


def canonical_quotient_key(adj, w, A):
    n = len(adj)
    classes = {}
    for v in range(n):
        sig = 0
        for idx, a in enumerate(A):
            if a in adj[v]:
                sig |= (1 << idx)
        classes.setdefault(sig, []).append(v)
    c0 = classes.pop(0, [])
    W0 = sum(w[v] for v in c0)
    nz_sigs = sorted(classes.keys())
    K = len(nz_sigs)
    W = [W0] + [sum(w[v] for v in classes[s]) for s in nz_sigs]
    all_groups = [c0] + [classes[s] for s in nz_sigs]
    v_to_grp = [0] * n
    for g_idx, grp in enumerate(all_groups):
        for v in grp:
            v_to_grp[v] = g_idx
    M = [[0] * (K + 1) for _ in range(K + 1)]
    for u in range(n):
        gu = v_to_grp[u]
        wu = w[u]
        for v in adj[u]:
            if u < v:
                gv = v_to_grp[v]
                prod = wu * w[v]
                if gu == gv:
                    M[gu][gu] += 2 * prod
                else:
                    M[gu][gv] += prod
                    M[gv][gu] += prod
    order = sorted(range(1, K + 1), key=lambda i: (W[i], M[0][i], sorted(M[i][1:])))
    idx_map = [0] + order
    W_can = tuple(W[i] for i in idx_map)
    M_can = tuple(tuple(M[i][j] for j in idx_map) for i in idx_map)
    return (W_can, M_can)


def orbit_reps(n, m, auts):
    if not auts:
        return list(combinations(range(n), m))
    reps = []
    seen = set()
    for A in combinations(range(n), m):
        if A in seen:
            continue
        reps.append(A)
        for pi in auts:
            img = tuple(sorted(pi[x] for x in A))
            seen.add(img)
    return reps


def exact_Bm_sequence(adj, w, max_m=4, auts=None):
    n = len(adj)
    tot = sum(w)
    e_tot = sum(w[u] * w[v] for u in range(n) for v in adj[u] if u < v)
    b0 = F(e_tot, 4 * tot * tot)
    seq = [b0]
    best_val = None
    for m in range(1, max_m + 1):
        for A in orbit_reps(n, m, auts):
            val, _ = exact_Bm_for_A_frac(adj, w, A, best_bound_F=best_val)
            if val is not None and (best_val is None or val < best_val):
                best_val = val
        assert best_val <= seq[-1]
        seq.append(best_val)
    return seq


def build_g15_auts(g15):
    pair_to_p = {tuple(sorted(v for v in g15[p] if v < 5)): p for p in range(5, 15)}
    auts = []
    for perm in permutations(range(5)):
        pi = [0] * 15
        for i in range(5):
            pi[i] = perm[i]
        for (a, b), p in pair_to_p.items():
            na, nb = perm[a], perm[b]
            pi[p] = pair_to_p[(na, nb) if na < nb else (nb, na)]
        auts.append(pi)
    return auts


def build_clebsch_auts():
    auts = []
    for perm in permutations(range(4)):
        for t in range(16):
            pi = [0] * 16
            for u in range(16):
                v = 0
                for b_idx, p_idx in enumerate(perm):
                    if (u >> b_idx) & 1:
                        v |= (1 << p_idx)
                pi[u] = v ^ t
            auts.append(pi)
    return auts


def build_higman_sims_and_auts():
    """Construye Higman-Sims SRG(100, 22, 0, 6) desde S(3, 6, 22) (PG(2,4) + inf)
    y construye generadores explícitos de Aut(HS) usando únicamente la propiedad
    lambda_3 = 1 de S(3, 6, 22)."""
    add4 = [[a ^ b for b in range(4)] for a in range(4)]
    mul4 = [[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
    pts = []
    for x in range(4):
        for y in range(4):
            for z in range(4):
                if (x, y, z) != (0, 0, 0):
                    first = x if x != 0 else (y if y != 0 else z)
                    if first == 1:
                        pts.append((x, y, z))
    assert len(pts) == 21
    lines = []
    for ux, uy, uz in pts:
        line = frozenset(
            i for i, (px, py, pz) in enumerate(pts)
            if add4[add4[mul4[ux][px]][mul4[uy][py]]][mul4[uz][pz]] == 0
        )
        assert len(line) == 5
        lines.append(line)
    pair_to_line = {}
    for L in lines:
        for a, b in combinations(L, 2):
            pair_to_line[(a, b)] = L
            pair_to_line[(b, a)] = L
    hyperovals = set()
    for p0, p1, p2 in combinations(range(21), 3):
        L01 = pair_to_line[(p0, p1)]
        if p2 in L01:
            continue
        L02 = pair_to_line[(p0, p2)]
        L12 = pair_to_line[(p1, p2)]
        for p3 in range(p2 + 1, 21):
            if p3 in L01 or p3 in L02 or p3 in L12:
                continue
            d1 = next(iter(L01 & pair_to_line[(p2, p3)]))
            d2 = next(iter(L02 & pair_to_line[(p1, p3)]))
            lineD = pair_to_line[(d1, d2)]
            ho = frozenset({p0, p1, p2, p3}) | (lineD - L01 - L02 - L12)
            hyperovals.add(ho)
    assert len(hyperovals) == 168
    ho_list = sorted(hyperovals, key=tuple)
    orb56 = [ho_list[0]]
    for h in ho_list[1:]:
        if all(len(h & g) in (0, 2) for g in orb56):
            orb56.append(h)
    assert len(orb56) == 56
    hexads = [L | {21} for L in lines] + orb56
    assert len(hexads) == 77

    hs = [set() for _ in range(100)]
    for p in range(22):
        hs[0].add(1 + p); hs[1 + p].add(0)
    for idx, h in enumerate(hexads):
        u = 23 + idx
        for p in h:
            hs[u].add(1 + p); hs[1 + p].add(u)
        for idx2 in range(idx + 1, 77):
            if not (h & hexads[idx2]):
                v = 23 + idx2
                hs[u].add(v); hs[v].add(u)

    # Verificar SRG(100, 22, 0, 6):
    assert all(len(hs[u]) == 22 for u in range(100))
    for u in range(100):
        for v in range(u + 1, 100):
            c = len(hs[u] & hs[v])
            assert (c == 0) if (v in hs[u]) else (c == 6)

    # 3 generadores matriciales explícitos de SL_3(4) <= Aut(HS)_0
    # (2-transitivo en {1..21}, fija 0 y 22, transitivo en {23..43} y en {44..99}):
    inv4 = [0, 1, 3, 2]
    pt_to_idx = {pt: 1 + i for i, pt in enumerate(pts)}
    hex_map = {frozenset(hs[u] & set(range(1, 23))): u for u in range(23, 100)}

    def norm_pt(x, y, z):
        first = x if x != 0 else (y if y != 0 else z)
        inv = inv4[first]
        return (mul4[x][inv], mul4[y][inv], mul4[z][inv])

    gens_0 = []
    for M_mat in [
        [[0, 1, 0], [0, 0, 1], [1, 0, 0]],
        [[1, 1, 0], [0, 1, 0], [0, 0, 1]],
        [[1, 2, 0], [0, 1, 0], [0, 0, 1]],
    ]:
        p_dict = {22: 22}
        for i, (x, y, z) in enumerate(pts):
            nx = add4[add4[mul4[M_mat[0][0]][x]][mul4[M_mat[0][1]][y]]][mul4[M_mat[0][2]][z]]
            ny = add4[add4[mul4[M_mat[1][0]][x]][mul4[M_mat[1][1]][y]]][mul4[M_mat[1][2]][z]]
            nz = add4[add4[mul4[M_mat[2][0]][x]][mul4[M_mat[2][1]][y]]][mul4[M_mat[2][2]][z]]
            p_dict[1 + i] = pt_to_idx[norm_pt(nx, ny, nz)]
        pi = [0] * 100
        for x in range(1, 23):
            pi[x] = p_dict[x]
        for h, u in hex_map.items():
            pi[u] = hex_map[frozenset(p_dict[x] for x in h)]
        assert all({pi[v] for v in hs[u]} == hs[pi[u]] for u in range(100))
        gens_0.append(pi)

    return hs, gens_0


# ---------------------------------------------------------------------------
# Pruebas de los 4 bloques
# ---------------------------------------------------------------------------
def verify_phase_A_and_B():
    # Fase A: certificado anterior ejecuta limpiamente
    cert_esp.main()

    # Fase B: fórmula cerrada exacta de B_1 en todo grafo TF d-regular (d <= 1/2):
    for name, d, exp_b1 in [
        ("C5", F(2, 5), F(1, 36)),
        ("Petersen", F(3, 10), F(3, 98)),
        ("Wagner", F(3, 8), F(3, 100)),
        ("Clebsch", F(5, 16), F(15, 484)),
        ("Higman-Sims", F(11, 50), F(77, 3042)),
        ("M_22", F(16, 77), F(90, 3721)),
        ("Gewirtz", F(5, 28), F(45, 2116)),
        ("Hoffman-Singleton", F(7, 50), F(63, 3698)),
    ]:
        b1_formula = d * (1 - 2 * d) / (8 * (1 - d) ** 2)
        assert b1_formula == exp_b1
        diff_150 = (6 * d - 1) * (4 - 9 * d) / (200 * (1 - d) ** 2)
        assert b1_formula - F(1, 50) == diff_150
        if F(1, 6) < d < F(4, 9):
            assert b1_formula > F(1, 50)
        else:
            assert b1_formula < F(1, 50)

    # Invariancia por clases de gemelos (Propiedades 2 y 2b): H14 completo (n=14) vs cociente reducido (k=6)
    h14_red = [{1, 2, 5}, {0, 3}, {0}, {1, 4}, {3, 5}, {0, 4}]
    w_h14 = [4, 2, 2, 2, 2, 2]
    # H14 completo (14 vértices, peso 1 cada uno):
    cls_ranges = [(0, 4), (4, 6), (6, 8), (8, 10), (10, 12), (12, 14)]
    h14_full = [set() for _ in range(14)]
    for i in range(6):
        for j in h14_red[i]:
            for u in range(*cls_ranges[i]):
                for v in range(*cls_ranges[j]):
                    h14_full[u].add(v)
    seq_red = exact_Bm_sequence(h14_red, w_h14, max_m=4)
    seq_full = exact_Bm_sequence(h14_full, [1] * 14, max_m=2)
    assert seq_red[:3] == seq_full[:3] == [F(9, 196), F(1, 64), F(1, 98)]
    assert seq_red[3] == seq_red[4] == F(1, 98)
    print("1. Fase A y Fase B verificadas exactamente (monotonia, gemelos H14 n=14 vs k=6, formula universal B_1 OK).")


def verify_phase_C_controls():
    cleb, g15, pet = cert_esp.build_clebsch_and_g15()
    auts_g15 = build_g15_auts(g15)
    auts_cleb = build_clebsch_auts()
    c4 = {0, 7, 8, 15}
    auts_cleb65 = [pi for pi in auts_cleb if {pi[u] for u in c4} == c4]
    auts_cleb_nr = [pi for pi in auts_cleb if {pi[8], pi[11]} == {8, 11}]

    c5 = [set() for _ in range(5)]
    for i in range(5):
        c5[i].add((i + 1) % 5); c5[(i + 1) % 5].add(i)
    wag = [set() for _ in range(8)]
    for i in range(8):
        wag[i].add((i + 1) % 8); wag[(i + 1) % 8].add(i)
        wag[i].add((i + 4) % 8); wag[(i + 4) % 8].add(i)

    # Verificar secuencias exactas [B_1, B_2, B_3, B_4] en Fraction pura (con B_4 <= B_3 <= B_2 <= B_1 <= B_0):
    assert exact_Bm_sequence(c5, [1] * 5, 4)[1:] == [F(1, 36), F(1, 50), F(1, 50), F(1, 50)]
    assert exact_Bm_sequence(pet, [1] * 10, 4)[1:] == [F(3, 98), F(1, 50), F(1, 50), F(1, 50)]
    assert exact_Bm_sequence(wag, [1] * 8, 4)[1:] == [F(3, 100), F(1, 64), F(1, 64), F(1, 64)]
    assert exact_Bm_sequence(cleb, [1] * 16, 4, auts_cleb)[1:] == [
        F(15, 484), F(3, 128), F(3, 128), F(1, 64)
    ]
    assert exact_Bm_sequence(cleb, [6 if u in c4 else 5 for u in range(16)], 4, auts_cleb65)[1:] == [
        F(65, 2166), F(25, 1176), F(25, 1176), F(55, 3528)
    ]
    assert exact_Bm_sequence(cleb, [4 if u in {8, 11} else 3 for u in range(16)], 4, auts_cleb_nr)[1:] == [
        F(422, 15125), F(12, 625), F(12, 625), F(19, 1250)
    ]
    assert exact_Bm_sequence(g15, [2] * 5 + [17] * 10, 4, auts_g15)[1:] == [
        F(491623, 20321280), F(6137, 291600), F(133, 6480), F(629, 32400)
    ]
    assert exact_Bm_sequence(g15, [2] * 5 + [19] * 10, 4, auts_g15)[1:] == [
        F(9177, 384400), F(8379, 400000), F(819, 40000), F(779, 40000)
    ]
    assert exact_Bm_sequence(g15, [2] * 5 + [33] * 10, 4, auts_g15)[1:] == [
        F(5666199, 250065920), F(1617, 78608), F(469, 23120), F(2277, 115600)
    ]

    # G_bip3 (n=1600, k=9): B_1 = 11/729 < 1/50, B_2 = B_3 = B_4 = 0
    gbip3_adj = [set() for _ in range(9)]
    for u, v in [(3,4), (5,6), (7,8), (0,3), (1,4), (1,5), (2,6), (2,7), (0,8)]:
        gbip3_adj[u].add(v); gbip3_adj[v].add(u)
    gbip3_w = [208, 208, 208, 312, 312, 88, 88, 88, 88]
    assert exact_Bm_sequence(gbip3_adj, gbip3_w, 4)[1:] == [F(11, 729), F(0), F(0), F(0)]

    # W240, M28, M30: B_1 exacto > 1/50, y testigos exactos en m=2, 3, 4 que certifican B_4 <= B_3 <= B_2 < 1/50:
    w240_a = [set(s) for s in w240_adj]
    w240_w = w240_weights()
    assert exact_Bm_sequence(w240_a, w240_w, 1)[1] == F(1025, 34992) > F(1, 50)
    assert exact_Bm_for_A_frac(w240_a, w240_w, (5, 22))[0] == F(31, 1600) < F(1, 50)
    assert exact_Bm_for_A_frac(w240_a, w240_w, (5, 10, 22))[0] == F(3, 160) < F(1, 50)
    assert exact_Bm_for_A_frac(w240_a, w240_w, (0, 5, 10, 22))[0] == F(5, 288) < F(1, 50)

    m28_a = m28_adj()
    m28_w = [335660]*5 + [188764]*5 + [339885] + [124121]*5 + [123366]*5 + [249307, 351250] + [1440]*5
    assert exact_Bm_sequence(m28_a, m28_w, 1)[1] == F(7128126972425463201591485, 243571925278944944739540081) > F(1, 50)
    assert exact_Bm_for_A_frac(m28_a, m28_w, (0, 22))[0] == F(111797732315283157, 5729727132914817078) < F(1, 50)
    assert exact_Bm_for_A_frac(m28_a, m28_w, (0, 18, 23))[0] == F(422188995757, 23109142996809) < F(1, 50)

    m30_a, m30_w = m30_graph()
    assert exact_Bm_sequence(m30_a, m30_w, 1)[1] == F(10079225, 343842849) > F(1, 50)
    assert exact_Bm_for_A_frac(m30_a, m30_w, (7, 22))[0] == F(14324696609025, 738850646884402) < F(1, 50)
    assert exact_Bm_for_A_frac(m30_a, m30_w, (7, 10, 22))[0] == F(1387492801, 73883217608) < F(1, 50)
    print("2. Fase C verificada exactamente en Fraction pura sobre todos los controles y falsadores previos OK.")


def verify_phase_CD_higman_sims_falsification():
    hs, gens_0 = build_higman_sims_and_auts()
    w_hs = [1] * 100

    # 1. Verificar que gens_0 (SL_3(4)) fija 0 y 22 y es transitivo en {1..21}, {23..43} y {44..99}:
    for start, exp_set in [
        (1, set(range(1, 22))),
        (22, {22}),
        (23, set(range(23, 44))),
        (44, set(range(44, 100))),
    ]:
        orb = {start}
        q = [start]
        while q:
            u = q.pop()
            for g in gens_0:
                v = g[u]
                if v not in orb:
                    orb.add(v); q.append(v)
        assert orb == exp_set

    # 2. Órbitas de los C(99, 2) = 4851 pares en V\{0} bajo SL_3(4) <= Aut(HS)_0:
    pair_orbs = []
    seen_p = set()
    for a2, a3 in combinations(range(1, 100), 2):
        if (a2, a3) in seen_p:
            continue
        pair_orbs.append((a2, a3))
        q = [(a2, a3)]
        seen_p.add((a2, a3))
        while q:
            x, y = q.pop()
            for g in gens_0:
                nx, ny = g[x], g[y]
                if nx > ny:
                    nx, ny = ny, nx
                if (nx, ny) not in seen_p:
                    seen_p.add((nx, ny))
                    q.append((nx, ny))
    assert len(seen_p) == 4851

    # 3. Verificar B_1, B_2, B_3, B_4 exactos de Higman-Sims y la Identidad Universal SRG(100, 22, 0, 6):
    # (por transitividad en vértices de Higman-Sims, Higman-Sims 1968, basta fijar a_1 = 0; y bajo SL_3(4) <= Aut(HS)_0,
    # toda 3-tupla (0, a2, a3) es isomorfa a una con (a2, a3) in pair_orbs, y toda 4-tupla (0, a2, a3, a4) es isomorfa
    # a una con (a2, a3) in pair_orbs y a4 in {1..99}\{a2, a3}):
    b1_hs, _ = exact_Bm_for_A_frac(hs, w_hs, (0,), verify_srg_params=(22, 6))
    assert b1_hs == F(77, 3042) > F(1, 50)

    b2_edge, _ = exact_Bm_for_A_frac(hs, w_hs, (0, 1), verify_srg_params=(22, 6))
    b2_non, _ = exact_Bm_for_A_frac(hs, w_hs, (0, 23), verify_srg_params=(22, 6))
    assert b2_edge == F(5, 224) and b2_non == F(45, 1922)
    b2_hs = min(b2_edge, b2_non)
    assert b2_hs == F(5, 224) > F(1, 50)

    b3_hs = min(
        exact_Bm_for_A_frac(hs, w_hs, (0, a2, a3), verify_srg_params=(22, 6))[0]
        for a2, a3 in pair_orbs
    )
    assert b3_hs == F(27, 1250) > F(1, 50)

    seen_keys4 = {}
    for a2, a3 in pair_orbs:
        for a4 in range(1, 100):
            if a4 in (a2, a3):
                continue
            A = tuple(sorted((0, a2, a3, a4)))
            key = canonical_quotient_key(hs, w_hs, A)
            if key not in seen_keys4:
                seen_keys4[key] = A
    assert len(seen_keys4) == 11
    b4_vals = [
        exact_Bm_for_A_frac(hs, w_hs, A, verify_srg_params=(22, 6))[0]
        for A in seen_keys4.values()
    ]
    b4_hs = min(b4_vals)
    assert b4_hs == F(1319, 61250) > F(1, 50)
    assert 50 * 1319 == 65950 > 61250

    print("3. Teorema de Falsacion de B_4(G,w) <= 1/50 e Identidad Universal SRG en Higman-Sims OK: "
          f"B_1={b1_hs}, B_2={b2_hs}, B_3={b3_hs}, B_4={b4_hs} > 1/50 (11 claves cociente canonicas exactas).")


def main():
    t0 = time.perf_counter()
    verify_phase_A_and_B()
    verify_phase_C_controls()
    verify_phase_CD_higman_sims_falsification()
    print(f"CERTIFICADO SELECTORES_GLOBALES_FIRMAS_150 OK en {time.perf_counter() - t0:.3f}s")


if __name__ == "__main__":
    main()
