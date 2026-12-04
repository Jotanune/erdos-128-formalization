r"""Generador autocontenido de certificados racionales globales para beta(G,w) < T < 49/2000 en Erdős 128.

Cero dependencias externas (solo biblioteca estandar de Python).
Usa los mecanismos matematicos exactos:
  - Guardas globales L04 (completacion por independencia), L08 (momento puro / M1_shifted),
    L09 (i <= 1/25 => beta <= 3/125 < T), L10 (x <= 1/3 y x in [23/50, 1/2]).
  - Momentos lineales exactos M1, M2, M3, M2+ y M5 sobre el independiente U = {W > 1/2}.
  - Envolvente concava racional exacta (5 lineas en Fraction) de c1*|m_b| - c2*m_b^2 en [-1, m_top].
  - Consumidor cubico simple (jb_cubic) + contraste acoplado (hminus/Bx) con convexidad exacta en m.
  - Aritmetica centrada 4D exacta (CBox), particion exacta en q y biseccion adaptativa en d.
  - Pre-filtro float CBoxF + planos de corte LP; cada hoja emitida se certifica 100% en Fraction exacto.
"""
from fractions import Fraction as F
from math import comb
from concurrent.futures import ProcessPoolExecutor
import argparse
import hashlib
import heapq
import json
import math
import os
import time
from pathlib import Path

if not __debug__:
    raise RuntimeError("Ejecutar sin -O")

I_BCL = F(2, 47)
R_BCL = F(3197, 10000)
ROOT_BOXES = (
    ((F(1, 3), F(3, 8)), (F(0), F(1)), (F(1, 25), I_BCL), (F(0), F(1))),
    ((F(3, 8), F(23, 50)), (F(0), F(1)), (F(1, 25), I_BCL), (F(0), F(1))),
)


# ============================================================================
# 1. ARITMETICA EXACTA (Box + CBox 4D)
# ============================================================================

class Box:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        self.lo = lo if isinstance(lo, F) else F(lo)
        self.hi = self.lo if hi is None else (hi if isinstance(hi, F) else F(hi))
        assert self.lo <= self.hi

    def __add__(self, o):
        if not isinstance(o, Box):
            o = Box(o)
        return Box(self.lo + o.lo, self.hi + o.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self, o):
        if not isinstance(o, Box):
            o = Box(o)
        return Box(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, o):
        if not isinstance(o, Box):
            o = Box(o)
        return Box(o.lo - self.hi, o.hi - self.lo)

    def __mul__(self, o):
        if not isinstance(o, Box):
            v = o if isinstance(o, F) else F(o)
            return Box(self.lo * v, self.hi * v) if v >= 0 else Box(self.hi * v, self.lo * v)
        a, b, c, d = self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi
        return Box(min(a, b, c, d), max(a, b, c, d))

    __rmul__ = __mul__

    def __truediv__(self, o):
        if not isinstance(o, Box):
            v = o if isinstance(o, F) else F(o)
            assert v != 0
            return Box(self.lo / v, self.hi / v) if v > 0 else Box(self.hi / v, self.lo / v)
        assert o.lo > 0 or o.hi < 0
        return self * Box(F(1) / o.hi, F(1) / o.lo)

    def __rtruediv__(self, o):
        return Box(o) / self

    def sq(self):
        if self.lo <= 0 <= self.hi:
            return Box(F(0), max(self.lo * self.lo, self.hi * self.hi))
        a, b = self.lo * self.lo, self.hi * self.hi
        return Box(min(a, b), max(a, b))


_CBOX_D = 100_000_000


def _round_f_exact(x, D=_CBOX_D):
    """Exact pure-integer nearest rational with denominator D (zero floats)."""
    if x.denominator <= D:
        return x, F(0)
    n, d = x.numerator, x.denominator
    if n >= 0:
        q = (2 * n * D + d) // (2 * d)
    else:
        q = -((2 * (-n) * D + d) // (2 * d))
    xr = F(q, D)
    return xr, abs(x - xr)


class CBox:
    __slots__ = ("hw", "val", "g", "rad")

    def __init__(self, hw, val, g=None, rad=F(0)):
        self.hw = hw
        v = val if isinstance(val, F) else F(val)
        gg = (F(0), F(0), F(0), F(0)) if g is None else g
        r = rad if isinstance(rad, F) else F(rad)
        if v.denominator > _CBOX_D:
            v, err = _round_f_exact(v)
            r = r + err
        if (gg[0].denominator > _CBOX_D or gg[1].denominator > _CBOX_D or
                gg[2].denominator > _CBOX_D or gg[3].denominator > _CBOX_D):
            ng = []
            for k in range(4):
                gk, ek = _round_f_exact(gg[k])
                ng.append(gk)
                if ek:
                    r = r + ek * hw[k]
            gg = (ng[0], ng[1], ng[2], ng[3])
        if r.denominator > _CBOX_D:
            r = F((r.numerator * _CBOX_D + r.denominator - 1) // r.denominator, _CBOX_D)
        self.val = v
        self.g = gg
        self.rad = r

    @staticmethod
    def var(hw, idx, mid):
        g = [F(0), F(0), F(0), F(0)]
        g[idx] = F(1)
        return CBox(hw, mid, tuple(g), F(0))

    @staticmethod
    def from_box(hw, b):
        mid = (b.lo + b.hi) / 2
        return CBox(hw, mid, (F(0), F(0), F(0), F(0)), (b.hi - b.lo) / 2)

    def lin_rad(self):
        hw, g = self.hw, self.g
        return abs(g[0]) * hw[0] + abs(g[1]) * hw[1] + abs(g[2]) * hw[2] + abs(g[3]) * hw[3]

    def total_rad(self):
        return self.lin_rad() + self.rad

    @property
    def lo(self):
        return self.val - self.total_rad()

    @property
    def hi(self):
        return self.val + self.total_rad()

    def to_box(self):
        tr = self.total_rad()
        return Box(self.val - tr, self.val + tr)

    def __neg__(self):
        g = self.g
        return CBox(self.hw, -self.val, (-g[0], -g[1], -g[2], -g[3]), self.rad)

    def __add__(self, o):
        if isinstance(o, CBox):
            g1, g2 = self.g, o.g
            return CBox(self.hw, self.val + o.val, (g1[0] + g2[0], g1[1] + g2[1], g1[2] + g2[2], g1[3] + g2[3]), self.rad + o.rad)
        if isinstance(o, Box):
            return self + CBox.from_box(self.hw, o)
        v = o if isinstance(o, F) else F(o)
        return CBox(self.hw, self.val + v, self.g, self.rad)

    __radd__ = __add__

    def __sub__(self, o):
        return self + (-o)

    def __rsub__(self, o):
        return (-self) + o

    def __mul__(self, o):
        if isinstance(o, CBox):
            v1, v2 = self.val, o.val
            g1, g2 = self.g, o.g
            L1, L2 = self.lin_rad(), o.lin_rad()
            r1, r2 = self.rad, o.rad
            ng = (v2 * g1[0] + v1 * g2[0], v2 * g1[1] + v1 * g2[1], v2 * g1[2] + v1 * g2[2], v2 * g1[3] + v1 * g2[3])
            nrad = abs(v1) * r2 + abs(v2) * r1 + (L1 + r1) * (L2 + r2)
            return CBox(self.hw, v1 * v2, ng, nrad)
        if isinstance(o, Box):
            return self * CBox.from_box(self.hw, o)
        v = o if isinstance(o, F) else F(o)
        g = self.g
        return CBox(self.hw, self.val * v, (g[0] * v, g[1] * v, g[2] * v, g[3] * v), self.rad * abs(v))

    __rmul__ = __mul__

    def sq(self):
        v, g = self.val, self.g
        tr = self.total_rad()
        return CBox(self.hw, v * v, (2 * v * g[0], 2 * v * g[1], 2 * v * g[2], 2 * v * g[3]), 2 * abs(v) * self.rad + tr * tr)

    def inv(self):
        v, g = self.val, self.g
        tr = self.total_rad()
        av = abs(v)
        assert tr < av
        iv = F(1) / v
        iv2 = iv * iv
        ng = (-g[0] * iv2, -g[1] * iv2, -g[2] * iv2, -g[3] * iv2)
        nrad = self.rad * iv2 + (tr * tr) * iv2 / (av - tr)
        return CBox(self.hw, iv, ng, nrad)

    def __truediv__(self, o):
        if isinstance(o, CBox):
            return self * o.inv()
        if isinstance(o, Box):
            return self * CBox.from_box(self.hw, o).inv()
        v = o if isinstance(o, F) else F(o)
        return self * (F(1) / v)

    def __rtruediv__(self, o):
        return (o if isinstance(o, CBox) else CBox(self.hw, o)) * self.inv()


def psi_exact(a, small):
    return (F(3, 2) * a * a - F(5, 4) * a + F(9, 32)) if small else (a * (F(1, 2) - a) / 2)


def alpha_cap(T):
    assert F(3, 128) < T < F(1, 32)
    lo, hi = 3333, 3750
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if psi_exact(F(mid, 10000), True) < T:
            hi = mid
        else:
            lo = mid
    res = F(hi, 10000)
    assert F(1, 3) <= res <= F(3, 8) and psi_exact(res, True) < T
    return res


def _bernstein_nonneg(coeffs, lo, hi, depth=12):
    deg = len(coeffs) - 1
    power = [sum(coeffs[j] * comb(j, k) * lo ** (j - k) * (hi - lo) ** k for j in range(k, deg + 1)) for k in range(deg + 1)]
    bern = [sum(power[j] * F(comb(k, j), comb(deg, j)) for j in range(k + 1)) for k in range(deg + 1)]
    if min(bern) >= 0:
        return True
    if max(bern) < 0 or depth == 0:
        return False
    mid = (lo + hi) / 2
    return _bernstein_nonneg(coeffs, lo, mid, depth - 1) and _bernstein_nonneg(coeffs, mid, hi, depth - 1)


def build_minorants(T):
    high = F(8, 3) * T - F(1, 72)
    out = [(2 * T, 4 * T, 2 * T + F(4, 3) * (2 * T - F(1, 24)), F(0))]
    for gamma in (F(0), T, F(3, 100), F(1, 25)):
        for n in (6, 8, 10, 12, 14):
            a = F(n, 100)
            deriv = (4 * T - F(1, 6)) / (1 - a) ** 2 + F(1, 6) + a / 3
            endp = 6 * deriv - 2 * a
            c0 = endp / 6 - gamma
            sl = gamma - F(1, 6)
            if min(c0, c0 + sl / 3) < 0:
                continue
            b = deriv - 2 * gamma * a
            A = (2 * T * (1 + a) - a ** 3 / 6) / (1 - a) - deriv * a + gamma * a * a
            middle = [2 * T - A, 2 * T - b + A, b - gamma - F(1, 24), gamma - F(1, 24)]
            last = [high - A, 2 * high - b, high - gamma]
            if _bernstein_nonneg(middle, F(1, 3), F(1, 2)) and _bernstein_nonneg(last, F(1, 2), F(1)):
                out.append((A, b, gamma, a))
    return out


def build_tangents(T):
    """Exact certified affine minorants A + b*z <= F(z) on [0, 1] for jb_cubic."""
    res = []
    for n in range(0, 501, 5):
        a = F(n, 1000)
        b = (4 * T - F(1, 6)) / (1 - a) ** 2 + F(1, 6) + a / 3
        A = (2 * T * (1 + a) - a ** 3 / 6) / (1 - a) - b * a
        endp = 6 * b - 2 * a
        vtx = b / (4 * T) - 1
        if 0 <= endp <= 1 and endp >= vtx and 2 * T * (1 + endp) ** 2 >= A + b * endp:
            res.append((a, A, b))
    assert res
    return res


def max_quad_box(a_lo, b_hi, c_hi, x0, x1):
    if a_lo > 0:
        xs = b_hi / (2 * a_lo)
        if xs < x0:
            xs = x0
        elif xs > x1:
            xs = x1
        return -a_lo * xs * xs + b_hi * xs + c_hi
    v0 = -a_lo * x0 * x0 + b_hi * x0 + c_hi
    v1 = -a_lo * x1 * x1 + b_hi * x1 + c_hi
    return v0 if v0 >= v1 else v1


# ============================================================================
# 2. PARAMETROS DE CAJA Y EVALUADORES EXACTOS EN FRACTION
# ============================================================================

def box_params(T, alpha, raw_box):
    x, z, cost, L = (Box(*raw_box[k]) for k in range(4))
    assert x.hi <= F(3, 8) or x.lo >= F(3, 8)
    small = x.hi <= F(3, 8)
    y = 1 - x
    xy = Box(x.lo * (1 - x.lo), x.hi * (1 - x.hi))
    p = F(1, 2) / y
    q = 1 - p
    h = x / y

    jlo = 4 * T * y.sq()
    jhi_lo = min(I_BCL, I_BCL + psi_exact(x.hi, small) - T)
    jhi_hi = min(I_BCL, I_BCL + psi_exact(x.lo, small) - T)
    if jlo.lo > jhi_hi or jhi_lo > jhi_hi:
        return None, "j_range_empty"
    jhi = Box(jhi_lo, jhi_hi)
    j_lo_v = min((1 - z.lo) * jlo.lo + z.lo * jhi.lo, (1 - z.hi) * jlo.lo + z.hi * jhi.lo)
    j_hi_v = max((1 - z.lo) * jlo.hi + z.lo * jhi.hi, (1 - z.hi) * jlo.hi + z.hi * jhi.hi)
    if j_lo_v > j_hi_v:
        return None, "j_range_empty"
    j = Box(j_lo_v, j_hi_v)

    i_lo_eff = max(cost.lo, F(1, 25), j.lo, T + j.lo - psi_exact(x.lo, small))
    i_hi_eff = min(cost.hi, R_BCL / 2 - xy.lo * L.lo)
    if i_lo_eff > i_hi_eff:
        return None, "cost_incompatible"
    i_eff = Box(i_lo_eff, i_hi_eff)

    mu = j / y.sq()
    r = 2 * mu
    k_val = 4 * T
    a_F = 3 + 4 * k_val
    b_F = 1 + 3 * k_val
    m_star = max(mu.lo, min(mu.hi, b_F / (2 * a_F)))
    F_max = -a_F * m_star * m_star + b_F * m_star - k_val
    if F_max < 0:
        j_pure_lo = T / h.hi
        if j_pure_lo > j.hi:
            return None, "momento_puro"
        if j_pure_lo > j.lo:
            j = Box(j_pure_lo, j.hi)
            i_lo_eff = max(i_eff.lo, j.lo, T + j.lo - psi_exact(x.lo, small))
            if i_lo_eff > i_eff.hi:
                return None, "momento_puro"
            i_eff = Box(i_lo_eff, i_eff.hi)
            mu = j / y.sq()
            r = 2 * mu

    if r.lo > (h * L).hi:
        return None, "r_gt_hL"
    if r.lo + (h * L).lo > alpha / y.lo:
        return None, "r_plus_hL_gt_alpha"
    s = (j - T) / (y.sq() * q)
    if s.hi <= 0:
        return None, "s_nonpositive"
    sig = (j * (1 - 2 * q) - T) / (y.sq() * q)
    if F_max < 0 and sig.hi < 0:
        return None, "momento_puro"
    # Exact algebraic domain clamping on L (sound: every valid point in raw_box satisfies all 4 bounds)
    L_lo_eff = max(L.lo, r.lo / h.hi)
    L_hi_eff = min(L.hi, (R_BCL / 2 - i_eff.lo) / xy.lo, (alpha / y.lo - r.lo) / h.lo)
    if s.lo > 0:
        mtop_raw = sig.hi / (s.lo if sig.hi >= 0 else s.hi)
        if 2 * L.lo - 1 > mtop_raw:
            return None, "mean_gt_mtop"
        L_hi_eff = min(L_hi_eff, (1 + mtop_raw) / 2)
    if L_lo_eff > L_hi_eff:
        return None, "L_clamped_empty"
    L = Box(L_lo_eff, L_hi_eff)
    i_hi_eff2 = min(i_eff.hi, R_BCL / 2 - xy.lo * L.lo)
    if i_eff.lo > i_hi_eff2:
        return None, "cost_incompatible"
    i_eff = Box(i_eff.lo, i_hi_eff2)

    t = (T - i_eff + j) / (y.sq() * q)
    C = (h * L + (j - T) / y.sq() - t) / p
    dmax = (alpha / 2) / y
    rest_lo = max(1 - alpha / y.lo, r.lo / (2 * s.hi)) if s.lo > 0 else F(0)
    use_U = (s.lo > 0) and (rest_lo > q.hi)
    f_lo = (1 - q.hi / rest_lo) if use_U else F(0)
    kap_hi = (q.hi / rest_lo) if use_U else F(0)

    return dict(
        T=T, alpha=alpha, small=small, x=x, y=y, xy=xy, p=p, q=q, h=h,
        j=j, i=i_eff, L=L, mu=mu, r=r, s=s, sig=sig, t=t, C=C, dmax=dmax,
        rest_lo=rest_lo, use_U=use_U, f_lo=f_lo, kap_hi=kap_hi,
    ), None


def verify_m1_shifted_exact(data, cdata, a0):
    """Exact Fraction CBox check of G1(d) + a0*(d - r) < 0 for ALL d >= 0 (zero wrapping!)."""
    cr, cs, csig, cp, cq = (cdata[k] for k in ("cr", "cs", "csig", "cp", "cq"))
    k_val = 4 * data["T"]
    rs_cb = cr * csig
    if rs_cb.hi + a0 * a0 / 4 >= 0:
        return False
    cqr = cq - cr
    c_cb = rs_cb - cqr.sq() + a0 * cqr
    b_cb = cs - 2 * k_val * cp + 2 * cqr - a0
    kp1 = 1 + k_val
    # Shift w = w* + u where w* = clamp(b_cb.val / (2*(1+k)), 0, q.hi)
    q_hi = data["q"].hi
    ws = max(F(0), min(q_hi, (b_cb.val / (2 * kp1)).limit_denominator(10000)))
    V_ws = (c_cb + b_cb * ws - kp1 * ws * ws).hi
    S_ws = (b_cb - 2 * kp1 * ws).to_box()
    # Max of S_ws*u - (1+k)*u^2 for u in [-ws, q_hi - ws]:
    v_pos = max_quad_box(kp1, S_ws.hi, F(0), F(0), q_hi - ws)
    v_neg = max_quad_box(kp1, -S_ws.lo, F(0), F(0), ws)
    return V_ws + (v_pos if v_pos >= v_neg else v_neg) < 0


def find_m1_shifted(data, raw_box):
    # Fast float CBoxF pre-check before touching Fraction CBox!
    cf = build_cbox_f_direct(data, raw_box)
    cr, cs, csig, cp, cq = (cf[k] for k in ("cr", "cs", "csig", "cp", "cq"))
    rs_cb = cr.mul(csig)
    rs_hi = rs_cb.hi()
    if rs_hi >= 0.0:
        return None
    k_val = 4.0 * float(data["T"])
    kp1 = 1.0 + k_val
    cqr = cq.sub(cr)
    c_base = rs_cb.sub(cqr.sq())
    b_base = cs.sub(cp.mul_s(2.0 * k_val)).add(cqr.mul_s(2.0))
    q_hi_f = float(data["q"].hi)

    def eval_f(a0_f):
        vh = rs_hi + 0.25 * a0_f * a0_f
        c_cb = c_base.add(cqr.mul_s(a0_f))
        b_cb = b_base.add_s(-a0_f)
        ws = max(0.0, min(q_hi_f, b_cb.val / (2.0 * kp1)))
        V_ws = c_cb.add(b_cb.mul_s(ws)).add_s(-kp1 * ws * ws).hi()
        S_lo, S_hi = b_cb.add_s(-2.0 * kp1 * ws).lo_hi()
        vp = fm_quad(kp1, S_hi, 0.0, 0.0, q_hi_f - ws)
        vn = fm_quad(kp1, -S_lo, 0.0, 0.0, ws)
        vl = V_ws + (vp if vp >= vn else vn)
        return vh, vl

    vh0, vl0 = eval_f(0.0)
    if vh0 < -1e-11 and vl0 < -1e-11:
        cdata = build_cbox(data, raw_box)
        if verify_m1_shifted_exact(data, cdata, F(0)):
            return F(0)
    lo_f, hi_f = 0.0, math.sqrt(-4.0 * rs_hi) * 0.9999
    best_a, best_v = None, 1e9
    for _ in range(18):
        mid = 0.5 * (lo_f + hi_f)
        vh, vl = eval_f(mid)
        mv = vh if vh >= vl else vl
        if mv < best_v:
            best_v, best_a = mv, mid
        if vl > vh:
            lo_f = mid
        else:
            hi_f = mid
    if best_a is not None and best_v < 0.0:
        cdata = build_cbox(data, raw_box)
        for denom in (1000, 10000, 100000):
            a0_q = F(best_a).limit_denominator(denom)
            if verify_m1_shifted_exact(data, cdata, a0_q):
                return a0_q
    return None


def build_cbox(data, raw_box):
    T = data["T"]
    b_x, b_z, b_i, b_L = raw_box[0], raw_box[1], (data["i"].lo, data["i"].hi), (data["L"].lo, data["L"].hi)
    hw = tuple((b[1] - b[0]) / 2 for b in (b_x, b_z, b_i, b_L))
    cx = CBox.var(hw, 0, (b_x[0] + b_x[1]) / 2)
    cz = CBox.var(hw, 1, (b_z[0] + b_z[1]) / 2)
    ci = CBox.var(hw, 2, (b_i[0] + b_i[1]) / 2)
    cL = CBox.var(hw, 3, (b_L[0] + b_L[1]) / 2)
    cy = 1 - cx
    cxy = cx * cy
    cp = F(1, 2) / cy
    cq = 1 - cp
    ch = cx / cy
    small = data["small"]
    cpsi = (F(3, 2) * cx.sq() - F(5, 4) * cx + F(9, 32)) if small else (cx * (F(1, 2) - cx) * F(1, 2))
    cy2 = cy.sq()
    cjlo = 4 * T * cy2
    psi_hi = psi_exact(b_x[0], small)
    psi_lo = psi_exact(b_x[1], small)
    if psi_hi <= T:
        cjhi = I_BCL + cpsi - T
    elif psi_lo >= T:
        cjhi = CBox(hw, I_BCL)
    else:
        cjhi = CBox.from_box(hw, Box(min(I_BCL, I_BCL + psi_lo - T), min(I_BCL, I_BCL + psi_hi - T)))
    cj = (1 - cz) * cjlo + cz * cjhi
    cmu = cj / cy2
    cr = 2 * cmu
    cy2q = cy2 * cq
    cs = (cj - T) / cy2q
    csig = cs - cr
    ct = (T - ci + cj) / cy2q
    cC = (ch * cL + (cj - T) / cy2 - ct) / cp
    return dict(
        hw=hw, cx=cx, cy=cy, cxy=cxy, cp=cp, cq=cq, ch=ch,
        cj=cj, ci=ci, cL=cL, cmu=cmu, cr=cr, cs=cs, csig=csig, ct=ct, cC=cC,
    )


def build_d_grid_exact(q_lo, q_hi, dmax_hi, cells):
    pts = [F(0)]
    if F(0) < q_lo < dmax_hi:
        pts.append(q_lo)
    if F(0) < q_hi < dmax_hi and q_hi != q_lo:
        pts.append(q_hi)
    pts.append(dmax_hi)
    out = []
    for s_i in range(len(pts) - 1):
        a, b = pts[s_i], pts[s_i + 1]
        if a >= b:
            continue
        if a == q_lo and b == q_hi:
            cnt = 1
        else:
            cnt = max(2, round(cells * float((b - a) / dmax_hi)))
        for k in range(cnt):
            out.append((a + (b - a) * k / cnt, a + (b - a) * (k + 1) / cnt))
    return out


def eval_dual_exact(data, cdata, dual_coeffs, obj_coeffs, ceiling, extra_cbox=None, init_cells=12, max_splits=40):
    """Exact Fraction adaptive-cell dual verifier with short-circuiting on refs!"""
    a0, e0, B, K, N, U2p, U5 = dual_coeffs
    assert B >= 0 and K >= 0 and N >= 0 and U2p >= 0 and U5 >= 0
    if not data["use_U"]:
        assert U2p == 0 and U5 == 0
    cJ, cB, eta, xi = obj_coeffs
    r, mu, s, sig, q, p, h, t, C, L = (cdata[k] for k in ("cr", "cmu", "cs", "csig", "cq", "cp", "ch", "ct", "cC", "cL"))
    k_val = 4 * data["T"]
    alpha = data["alpha"]
    y_lo = data["y"].lo
    dmax_hi = data["dmax"].hi
    f_lo = data["f_lo"]
    kap_hi = data["kap_hi"]
    q_lo, q_hi = data["q"].lo, data["q"].hi
    h_lo, h_hi = data["h"].lo, data["h"].hi
    t_lo = data["t"].lo
    C_box = data["C"]

    const_cb = cJ * mu + B * (r * sig) + K * mu + U2p * (-(1 + f_lo) * mu) + U5 * (kap_hi * mu) - e0 * L
    if extra_cbox is not None:
        const_cb = const_cb + extra_cbox

    C_low = const_cb - a0 * r + B * ((s - 2 * k_val * p) * q - k_val * q.sq() - r.sq()) + N * (C * q - k_val * q.sq())
    B_low = a0 + B * (2 * r + 2 * k_val * q - s + 2 * k_val * p) + N * (2 * k_val * q - C - t)
    A_low = B * (1 + k_val) + N * k_val

    C_high = const_cb - a0 * r - B * r.sq()
    B_high = a0 + 2 * B * r - N * t
    A_high = B

    inv_r = r.inv()
    aW1 = 4 * eta * inv_r
    aW0 = CBox(cdata["hw"], xi)
    aW1_b = aW1.to_box()
    aW0_b = aW0.to_box()

    br_data = []
    for is_U in (False, True):
        if not is_U:
            bW1 = -cJ - 2 * cB * inv_r + 4 * eta * inv_r + N * h
            bW0 = e0 + U5 * h
            cW1 = cB * inv_r - eta * inv_r
            cW0 = U2p * s - U5 * t
        else:
            bW1 = -cJ + 2 * cB * inv_r + 4 * eta * inv_r + N * h
            bW0 = CBox(cdata["hw"], e0)
            cW1 = -cB * inv_r - eta * inv_r - K + U2p * f_lo - U5 * kap_hi
            cW0 = CBox(cdata["hw"], F(0))
        br_data.append((is_U, bW1, bW0, cW1, cW0, bW1.to_box(), bW0.to_box()))

    w0_up = (alpha / y_lo) / h_lo
    w1_up = -F(1) / h_lo

    def eval_cell(dl, du):
        w = Box(max(F(0), q_lo - du), max(F(0), q_hi - dl))
        tail_b = C_box * w - k_val * w.sq()
        lo_W = dl / h_hi
        hi_W = min(F(1), (alpha / y_lo - dl) / h_lo)
        if dl > 0:
            quot = tail_b.hi / (dl if tail_b.hi >= 0 else du)
            hi_W = min(hi_W, (h_hi - t_lo + quot) / h_lo)
        elif tail_b.hi < 0:
            return None
        if lo_W > hi_W:
            return None

        D_box = Box(dl, du)
        dm = (dl + du) / 2
        hd = (du - dl) / 2
        if du <= q_lo:
            qmodes = ((C_low, B_low, A_low),)
        elif dl >= q_hi:
            qmodes = ((C_high, B_high, A_high),)
        else:
            qmodes = ((C_low, B_low, A_low), (C_high, B_high, A_high))

        aW_b = aW1_b * D_box + aW0_b
        cell_max = None
        for is_U, bW1, bW0, cW1, cW0, bW1_b, bW0_b in br_data:
            w_lo_br = max(F(1, 2), lo_W) if is_U else lo_W
            w_hi_br = hi_W if is_U else min(F(1, 2), hi_W)
            if w_lo_br > w_hi_br:
                continue

            aW_m = (aW1 * dm + aW0).val
            bW_m = (bW1 * dm + bW0).val
            if aW_m > 0:
                W_star = max(w_lo_br, min(w_hi_br, (bW_m / (2 * aW_m)).limit_denominator(2000)))
            else:
                W_star = w_hi_br if bW_m >= 0 else w_lo_br

            refs = [
                (W_star, F(0), w_lo_br - W_star, w_hi_br - W_star),
                (F(0), F(1) / h_hi, F(0), max(F(0), w_hi_br - dl / h_hi)),
                (w0_up, w1_up, min(F(0), w_lo_br - (w0_up + w1_up * dl)), F(0)),
            ]
            if w_hi_br == F(1, 2) and W_star != F(1, 2):
                refs.append((F(1, 2), F(0), w_lo_br - F(1, 2), F(0)))
            elif w_lo_br == F(1, 2) and W_star != F(1, 2):
                refs.append((F(1, 2), F(0), F(0), w_hi_br - F(1, 2)))

            bW_b = bW1_b * D_box + bW0_b
            for C_d0, B_d0, A_d0 in qmodes:
                C_d = C_d0 + cW0
                B_d = B_d0 + cW1
                best_br = None
                for w0, w1, dlt_lo, dlt_hi in refs:
                    if dlt_lo > dlt_hi:
                        continue
                    C_tot = C_d - aW0 * (w0 * w0) + bW0 * w0
                    B_tot = B_d - aW1 * (w0 * w0) - aW0 * (2 * w0 * w1) + bW1 * w0 + bW0 * w1
                    A_tot = A_d0 + aW1 * (2 * w0 * w1) + aW0 * (w1 * w1) - bW1 * w1
                    if w1 != 0:
                        cub_val = -(aW1 * (w1 * w1)) * (dm * dm * dm)
                        cub_slp = -(aW1 * (3 * w1 * w1 * dm * dm))
                        cub_q = aW1_b * (w1 * w1) * (3 * dm + Box(-hd, hd))
                        V_dm = (C_tot + B_tot * dm - A_tot * (dm * dm) + cub_val).hi
                        S_dm = (B_tot - A_tot * (2 * dm) + cub_slp).to_box()
                        A_u_lo = (A_tot.to_box() + cub_q).lo
                    else:
                        V_dm = (C_tot + B_tot * dm - A_tot * (dm * dm)).hi
                        S_dm = (B_tot - A_tot * (2 * dm)).to_box()
                        A_u_lo = A_tot.lo if isinstance(A_tot, CBox) else A_tot

                    v_pos = max_quad_box(A_u_lo, S_dm.hi, F(0), F(0), hd)
                    v_neg = max_quad_box(A_u_lo, -S_dm.lo, F(0), F(0), hd)
                    val_ref = V_dm + (v_pos if v_pos >= v_neg else v_neg)

                    wr_a, wr_b = w0 + w1 * dl, w0 + w1 * du
                    S_w = bW_b - 2 * aW_b * Box(min(wr_a, wr_b), max(wr_a, wr_b))
                    p_lo = max(F(0), dlt_lo)
                    n_hi = min(F(0), dlt_hi)
                    v_rem = None
                    if p_lo <= dlt_hi:
                        v_rem = max_quad_box(aW_b.lo, S_w.hi, F(0), p_lo, dlt_hi)
                    if dlt_lo <= n_hi:
                        vr2 = max_quad_box(aW_b.lo, -S_w.lo, F(0), -n_hi, -dlt_lo)
                        v_rem = vr2 if v_rem is None else max(v_rem, vr2)
                    tot = val_ref + v_rem
                    if best_br is None or tot < best_br:
                        best_br = tot
                        if ceiling is not None and best_br < ceiling:
                            break  # SHORT-CIRCUIT IN EXACT FRACTION!
                cell_max = best_br if cell_max is None else max(cell_max, best_br)
                if ceiling is not None and cell_max >= ceiling:
                    return cell_max
        return cell_max

    grid = build_d_grid_exact(q_lo, q_hi, dmax_hi, init_cells)
    if ceiling is not None:
        todo = [(dl, du, 0) for dl, du in reversed(grid)]
        splits = 0
        worst = None
        while todo:
            dl, du, lv = todo.pop()
            val = eval_cell(dl, du)
            if val is None:
                continue
            if val < ceiling:
                worst = val if worst is None else max(worst, val)
                continue
            if splits >= max_splits or lv >= 8:
                return False, val, splits
            splits += 1
            dm = (dl + du) / 2
            todo.append((dm, du, lv + 1))
            todo.append((dl, dm, lv + 1))
        return True, (worst if worst is not None else F(-1)), splits
    else:
        heap = []
        for dl, du in grid:
            val = eval_cell(dl, du)
            if val is not None:
                heapq.heappush(heap, (-float(val), val, dl, du, 0))
        if not heap:
            return False, None, 0
        splits = 0
        while splits < max_splits:
            _, val, dl, du, lv = heap[0]
            if lv >= 7 or du - dl <= F(1, 5000):
                break
            heapq.heappop(heap)
            splits += 1
            dm = (dl + du) / 2
            for a_c, b_c in ((dl, dm), (dm, du)):
                vc = eval_cell(a_c, b_c)
                if vc is not None:
                    heapq.heappush(heap, (-float(vc), vc, a_c, b_c, lv + 1))
            if not heap:
                return False, None, splits
        return True, heap[0][1], splits


def verify_jb_cubic_exact(data, tangents, Jtop, Btop, pieces=16):
    """Exact Fraction verification of simple L25 cubic consumer given certified J <= Jtop, B <= Btop."""
    if Jtop < 0 or Btop < 0:
        return True
    r, s, sig = data["r"], data["s"], data["sig"]
    x, y, xy, L, T = data["x"], data["y"], data["xy"], data["L"], data["T"]
    if s.lo <= 0 or r.lo <= 6 * Jtop or data["dmax"].hi <= 2 * Jtop:
        return False
    W_cap = min(F(1), Btop)
    P_cap = min(R_BCL / 2, (data["i"] + xy * L).hi)
    min_cost = max(data["i"].lo, T + data["j"].lo - psi_exact(x.lo, data["small"]))
    if min_cost > data["i"].hi:
        return True
    a_up = max(F(0), (data["i"] - data["j"]).hi)
    M_raw = min(F(1), max(F(0), 1 - 2 * L.lo + 2 * max(F(0), sig.hi) / s.lo))
    deg_c = data["alpha"] * x.hi / 2
    dmax = data["dmax"].hi

    for idx in range(pieces):
        m0 = Jtop * idx / pieces
        m1 = Jtop * (idx + 1) / pieces
        pur = 2 * (r.lo - 2 * m1 - 4 * Jtop) ** 2 / (r.hi * (1 - 2 * m0 / dmax))
        bx = deg_c * Jtop + min(F(0), 2 * a_up - deg_c) * m0
        corr_M = M_raw
        if data["use_U"]:
            num = sig.hi - 2 * data["f_lo"] * m0
            mtop = num / (s.lo if num >= 0 else s.hi)
            if 2 * L.lo - 1 > mtop:
                continue
            corr_M = min(M_raw, max(F(0), 1 - 2 * L.lo + 2 * max(F(0), mtop)))
        sav = pur - corr_M * W_cap
        cost_p = max(F(0), bx) / r.lo + y.hi ** 2 * Jtop + min(P_cap - min_cost, (xy * L).hi) / 2
        cost_p -= xy.lo * max(F(0), sav) / 4 + xy.hi * min(F(0), sav) / 4
        skew = min(F(1), y.hi * corr_M + x.hi * W_cap)
        # Check against best tangent debt
        debt = max(A_t - max(F(0), P_cap - b_t) * skew for _, A_t, b_t in tangents)
        if cost_p >= min_cost and cost_p >= debt:
            return False
    return True


def verify_contrast_band_exact(data, cdata, A, b, gamma, m0, m1, v_lin, alpha1, mode, dual_coeffs):
    x, y, xy, j, r, s, sig, cost, L = (data[k] for k in ("x", "y", "xy", "j", "r", "s", "sig", "i", "L"))
    cx, cy, cxy, cj, cr, cs, csig, ccost, cL = (cdata[k] for k in ("cx", "cy", "cxy", "cj", "cr", "cs", "csig", "ci", "cL"))
    alpha = data["alpha"]
    dmax = data["dmax"].hi
    lam = 1 - 8 * gamma
    actualP = cost + xy * L
    cP = ccost + cxy * cL
    crho = 2 * cP
    Pcap = min(R_BCL / 2, actualP.hi)
    price = max(F(0), Pcap - b)
    a_upper = max(F(0), (cost - j).hi)

    u = sig.hi / (s.lo if sig.hi >= 0 else s.hi)
    if data["use_U"]:
        num = sig.hi - 2 * data["f_lo"] * m0
        u = min(u, num / (s.lo if num >= 0 else s.hi))
    if 2 * L.lo - 1 > u:
        return True

    deg_cost = alpha * x.hi / 2
    cmean = 2 * cL - 1
    c1_hi = price * y.hi
    c2_lo = gamma * y.lo * y.lo
    mtop_c = min(F(1), u)
    uL_hi = min(F(0), mtop_c)
    if c2_lo > 0:
        uL = max(F(-1), min(uL_hi, -(c1_hi + alpha1) / (2 * c2_lo)))
        a0_hull = -c2_lo * uL * uL - (c1_hi + alpha1) * uL
    else:
        a0_hull = max(-(c1_hi + alpha1) * F(-1), -(c1_hi + alpha1) * uL_hi)
    if mtop_c > 0:
        if c2_lo > 0:
            uR = max(F(0), min(mtop_c, (c1_hi - alpha1) / (2 * c2_lo)))
            aR = -c2_lo * uR * uR + (c1_hi - alpha1) * uR
        else:
            aR = max(F(0), (c1_hi - alpha1) * mtop_c)
        if aR > a0_hull:
            a0_hull = aR

    use_conv = (dmax >= r.hi)
    endpoints = (m0, m1) if use_conv else ((m0, m1),)
    for ep in endpoints:
        me_D, me_U, me_lin = (ep, ep, ep) if use_conv else (ep[0], ep[1], ep[0])
        D = r.hi * (1 - 2 * me_D / dmax)
        U_val = r.lo - 2 * me_U
        c_const = (
            cxy * cL * (1 + lam) / 2
            + lam * cy * crho * cmean / 2
            - cxy * (4 * v_lin * U_val - 2 * v_lin * v_lin) / (4 * D)
            + a0_hull + alpha1 * cmean
            - A
        )
        cJ = deg_cost / r.lo + (y.sq() * (1 + lam)).hi + 4 * xy.hi * v_lin / D
        cB = price * x.hi
        if mode == "hminus":
            cJ += lam * a_upper / r.lo
            cB += lam * a_upper / 2
            c_const = c_const + min(F(0), 2 * a_upper - deg_cost) * me_lin / r.lo
        else:
            cJ += lam * deg_cost / r.lo
            c_const = c_const + (1 + lam) * min(F(0), 2 * a_upper - deg_cost) * me_lin / r.lo

        eta = (gamma * cx.sq() - lam * cx * (cy / 2 - crho) / 2).lo
        xi = (lam * cxy).lo
        ok, _, _ = eval_dual_exact(data, cdata, dual_coeffs, (cJ, cB, eta, xi), ceiling=F(0), extra_cbox=c_const, init_cells=4, max_splits=48)
        if not ok:
            return False
    return True


# ============================================================================
# 3. MOTOR FLOAT RAPIDO + SIMPLEX + PLANOS DE CORTE (SOLO PARA BUSQUEDA)
# ============================================================================

class CBoxF:
    __slots__ = ("hw", "val", "g0", "g1", "g2", "g3", "rad")

    def __init__(self, hw, val, g0=0.0, g1=0.0, g2=0.0, g3=0.0, rad=0.0):
        self.hw = hw; self.val = val; self.g0 = g0; self.g1 = g1; self.g2 = g2; self.g3 = g3; self.rad = rad

    def lin_rad(self):
        hw = self.hw
        return abs(self.g0) * hw[0] + abs(self.g1) * hw[1] + abs(self.g2) * hw[2] + abs(self.g3) * hw[3]

    def total_rad(self):
        return self.lin_rad() + self.rad

    def lo_hi(self):
        tr = self.total_rad()
        return self.val - tr, self.val + tr

    def hi(self):
        return self.val + self.total_rad()

    def lo(self):
        return self.val - self.total_rad()

    def add(self, o):
        return CBoxF(self.hw, self.val + o.val, self.g0 + o.g0, self.g1 + o.g1, self.g2 + o.g2, self.g3 + o.g3, self.rad + o.rad)

    def add_s(self, s):
        return CBoxF(self.hw, self.val + s, self.g0, self.g1, self.g2, self.g3, self.rad)

    def sub(self, o):
        return CBoxF(self.hw, self.val - o.val, self.g0 - o.g0, self.g1 - o.g1, self.g2 - o.g2, self.g3 - o.g3, self.rad + o.rad)

    def mul_s(self, s):
        return CBoxF(self.hw, self.val * s, self.g0 * s, self.g1 * s, self.g2 * s, self.g3 * s, self.rad * abs(s))

    def mul(self, o):
        v1, v2 = self.val, o.val
        L1, L2 = self.lin_rad(), o.lin_rad()
        r1, r2 = self.rad, o.rad
        return CBoxF(self.hw, v1 * v2, v2 * self.g0 + v1 * o.g0, v2 * self.g1 + v1 * o.g1,
                     v2 * self.g2 + v1 * o.g2, v2 * self.g3 + v1 * o.g3, abs(v1) * r2 + abs(v2) * r1 + (L1 + r1) * (L2 + r2))

    def sq(self):
        v = self.val; tr = self.total_rad()
        return CBoxF(self.hw, v * v, 2 * v * self.g0, 2 * v * self.g1, 2 * v * self.g2, 2 * v * self.g3, 2 * abs(v) * self.rad + tr * tr)

    def inv(self):
        v = self.val; tr = self.total_rad(); av = abs(v)
        iv = 1.0 / v; iv2 = iv * iv
        return CBoxF(self.hw, iv, -self.g0 * iv2, -self.g1 * iv2, -self.g2 * iv2, -self.g3 * iv2,
                     self.rad * iv2 + (tr * tr) * iv2 / max(1e-15, av - tr))


def fm_quad(a_lo, b_hi, c_hi, x0, x1):
    if a_lo > 0.0:
        xs = max(x0, min(x1, b_hi / (2.0 * a_lo)))
        return -a_lo * xs * xs + b_hi * xs + c_hi
    v0 = -a_lo * x0 * x0 + b_hi * x0 + c_hi
    v1 = -a_lo * x1 * x1 + b_hi * x1 + c_hi
    return v0 if v0 >= v1 else v1


def fm_mul(a0, a1, b0, b1):
    p1, p2, p3, p4 = a0 * b0, a0 * b1, a1 * b0, a1 * b1
    return min(p1, p2, p3, p4), max(p1, p2, p3, p4)


def build_cbox_f_direct(data, raw_box):
    b_x = (float(raw_box[0][0]), float(raw_box[0][1]))
    b_z = (float(raw_box[1][0]), float(raw_box[1][1]))
    b_i = (float(data["i"].lo), float(data["i"].hi))
    b_L = (float(data["L"].lo), float(data["L"].hi))
    hw = tuple(0.5 * (b[1] - b[0]) for b in (b_x, b_z, b_i, b_L))
    cx = CBoxF(hw, 0.5 * (b_x[0] + b_x[1]), 1.0, 0.0, 0.0, 0.0, 0.0)
    cz = CBoxF(hw, 0.5 * (b_z[0] + b_z[1]), 0.0, 1.0, 0.0, 0.0, 0.0)
    ci = CBoxF(hw, 0.5 * (b_i[0] + b_i[1]), 0.0, 0.0, 1.0, 0.0, 0.0)
    cL = CBoxF(hw, 0.5 * (b_L[0] + b_L[1]), 0.0, 0.0, 0.0, 1.0, 0.0)
    T = float(data["T"]); I_f = float(I_BCL)
    cy = CBoxF(hw, 1.0).sub(cx); cxy = cx.mul(cy); cp = cy.inv().mul_s(0.5)
    cq = CBoxF(hw, 1.0).sub(cp); ch = cx.mul(cy.inv())
    small = data["small"]
    cpsi = cx.sq().mul_s(1.5).add(cx.mul_s(-1.25)).add_s(9.0 / 32.0) if small else cx.mul(CBoxF(hw, 0.5).sub(cx)).mul_s(0.5)
    cy2 = cy.sq(); cjlo = cy2.mul_s(4.0 * T)
    psi_hi = float(psi_exact(raw_box[0][0], small)); psi_lo = float(psi_exact(raw_box[0][1], small))
    if psi_hi <= T:
        cjhi = cpsi.add_s(I_f - T)
    elif psi_lo >= T:
        cjhi = CBoxF(hw, I_f)
    else:
        lo_jh = min(I_f, I_f + psi_lo - T); hi_jh = min(I_f, I_f + psi_hi - T)
        cjhi = CBoxF(hw, 0.5 * (lo_jh + hi_jh), 0.0, 0.0, 0.0, 0.0, 0.5 * (hi_jh - lo_jh))
    cj = CBoxF(hw, 1.0).sub(cz).mul(cjlo).add(cz.mul(cjhi))
    cmu = cj.mul(cy2.inv()); cr = cmu.mul_s(2.0); inv_y2q = cy2.mul(cq).inv()
    cs = cj.add_s(-T).mul(inv_y2q); csig = cs.sub(cr)
    ct = cj.sub(ci).add_s(T).mul(inv_y2q)
    cC = ch.mul(cL).add(cj.add_s(-T).mul(cy2.inv())).sub(ct).mul(cp.inv())
    return dict(hw=hw, cx=cx, cy=cy, cxy=cxy, cp=cp, cq=cq, ch=ch, cj=cj, ci=ci, cL=cL, cmu=cmu, cr=cr, cs=cs, csig=csig, ct=ct, cC=cC)


def eval_dual_float(data, cf, dual_f, obj_f, ceiling, extra_cf=None, init_cells=12, max_splits=28):
    a0, e0, B, K, N, U2p, U5 = dual_f
    cJ, cB, eta, xi = obj_f
    r, mu, s, sig, q, p, h, t, C, L = (cf[k] for k in ("cr", "cmu", "cs", "csig", "cq", "cp", "ch", "ct", "cC", "cL"))
    hw = cf["hw"]; k_val = 4.0 * float(data["T"]); alpha = float(data["alpha"])
    y_lo = float(data["y"].lo); dmax_hi = float(data["dmax"].hi)
    f_lo = float(data["f_lo"]); kap_hi = float(data["kap_hi"])
    q_lo, q_hi = float(data["q"].lo), float(data["q"].hi)
    h_lo, h_hi = float(data["h"].lo), float(data["h"].hi)
    t_lo = float(data["t"].lo); C_lo, C_hi = float(data["C"].lo), float(data["C"].hi)

    const_cb = mu.mul_s(cJ + K - U2p * (1.0 + f_lo) + U5 * kap_hi).add(r.mul(sig).mul_s(B)).add(L.mul_s(-e0))
    if extra_cf is not None:
        const_cb = const_cb.add(extra_cf)

    q_sq = q.sq(); r_sq = r.sq(); s2kp = s.sub(p.mul_s(2.0 * k_val))
    C_low = const_cb.add(r.mul_s(-a0)).add(s2kp.mul(q).sub(q_sq.mul_s(k_val)).sub(r_sq).mul_s(B)).add(C.mul(q).sub(q_sq.mul_s(k_val)).mul_s(N))
    B_low = CBoxF(hw, a0).add(r.mul_s(2.0).add(q.mul_s(2.0 * k_val)).sub(s2kp).mul_s(B)).add(q.mul_s(2.0 * k_val).sub(C).sub(t).mul_s(N))
    A_low = B * (1.0 + k_val) + N * k_val
    C_high = const_cb.add(r.mul_s(-a0)).add(r_sq.mul_s(-B))
    B_high = CBoxF(hw, a0).add(r.mul_s(2.0 * B)).add(t.mul_s(-N))
    A_high = B

    inv_r = r.inv(); aW1 = inv_r.mul_s(4.0 * eta); aW1_lo, aW1_hi = aW1.lo_hi()
    br_data = []
    for is_U in (False, True):
        if not is_U:
            bW1 = inv_r.mul_s(-2.0 * cB + 4.0 * eta).add_s(-cJ).add(h.mul_s(N))
            bW0 = h.mul_s(U5).add_s(e0); cW1 = inv_r.mul_s(cB - eta); cW0 = s.mul_s(U2p).add(t.mul_s(-U5))
        else:
            bW1 = inv_r.mul_s(2.0 * cB + 4.0 * eta).add_s(-cJ).add(h.mul_s(N))
            bW0 = CBoxF(hw, e0); cW1 = inv_r.mul_s(-cB - eta).add_s(-K + U2p * f_lo - U5 * kap_hi); cW0 = CBoxF(hw, 0.0)
        br_data.append((is_U, bW1, bW0, cW1, cW0, bW1.lo_hi(), bW0.lo_hi()))
    w0_up = (alpha / y_lo) / h_lo; w1_up = -1.0 / h_lo
    last_sens = [0.0, 0.0, 0.0, 0.0]

    def eval_cell(dl, du):
        w_lo = max(0.0, q_lo - du); w_hi = max(0.0, q_hi - dl)
        tail_hi = fm_mul(C_lo, C_hi, w_lo, w_hi)[1] - k_val * w_lo * w_lo
        lo_W = dl / h_hi; hi_W = min(1.0, (alpha / y_lo - dl) / h_lo)
        if dl > 0.0:
            quot = tail_hi / (dl if tail_hi >= 0.0 else du)
            hi_W = min(hi_W, (h_hi - t_lo + quot) / h_lo)
        elif tail_hi < 0.0:
            return None
        if lo_W > hi_W:
            return None
        dm = 0.5 * (dl + du); hd = 0.5 * (du - dl)
        if du <= q_lo + 1e-15:
            qmodes = ((C_low, B_low, A_low),)
        elif dl >= q_hi - 1e-15:
            qmodes = ((C_high, B_high, A_high),)
        else:
            qmodes = ((C_low, B_low, A_low), (C_high, B_high, A_high))
        aW_lo, aW_hi = fm_mul(aW1_lo, aW1_hi, dl, du); aW_lo += xi; aW_hi += xi
        cell_max = None
        for is_U, bW1, bW0, cW1, cW0, (bW1_lo, bW1_hi), (bW0_lo, bW0_hi) in br_data:
            w_lo_br = max(0.5, lo_W) if is_U else lo_W
            w_hi_br = hi_W if is_U else min(0.5, hi_W)
            if w_lo_br > w_hi_br:
                continue
            aW_m = aW1.val * dm + xi; bW_m = bW1.val * dm + bW0.val
            W_star = max(w_lo_br, min(w_hi_br, bW_m / (2.0 * aW_m))) if aW_m > 0.0 else (w_hi_br if bW_m >= 0.0 else w_lo_br)
            refs = [(W_star, 0.0, w_lo_br - W_star, w_hi_br - W_star),
                    (0.0, 1.0 / h_hi, 0.0, max(0.0, w_hi_br - dl / h_hi)),
                    (w0_up, w1_up, min(0.0, w_lo_br - (w0_up + w1_up * dl)), 0.0)]
            if abs(w_hi_br - 0.5) < 1e-15 and abs(W_star - 0.5) > 1e-12:
                refs.append((0.5, 0.0, w_lo_br - 0.5, 0.0))
            elif abs(w_lo_br - 0.5) < 1e-15 and abs(W_star - 0.5) > 1e-12:
                refs.append((0.5, 0.0, 0.0, w_hi_br - 0.5))
            bW_lo, bW_hi = fm_mul(bW1_lo, bW1_hi, dl, du); bW_lo += bW0_lo; bW_hi += bW0_hi
            for C_d0, B_d0, A_d0 in qmodes:
                C_d = C_d0.add(cW0); B_d = B_d0.add(cW1)
                best_br = None
                best_vcb = None
                for w0, w1, dlt_lo, dlt_hi in refs:
                    if dlt_lo > dlt_hi:
                        continue
                    C_tot = C_d.add_s(-xi * w0 * w0).add(bW0.mul_s(w0))
                    B_tot = B_d.add(aW1.mul_s(-w0 * w0)).add_s(-2.0 * xi * w0 * w1).add(bW1.mul_s(w0)).add(bW0.mul_s(w1))
                    A_tot = CBoxF(hw, A_d0 + xi * w1 * w1).add(aW1.mul_s(2.0 * w0 * w1)).add(bW1.mul_s(-w1))
                    if w1 != 0.0:
                        c_dm3 = aW1.mul_s(-w1 * w1 * dm * dm * dm); c_3dm2 = aW1.mul_s(-3.0 * w1 * w1 * dm * dm)
                        cq_lo, _ = fm_mul(aW1_lo * w1 * w1, aW1_hi * w1 * w1, 3.0 * dm - hd, 3.0 * dm + hd)
                        V_cb = C_tot.add(B_tot.mul_s(dm)).add(A_tot.mul_s(-dm * dm)).add(c_dm3)
                        V_dm = V_cb.hi()
                        S_lo, S_hi = B_tot.add(A_tot.mul_s(-2.0 * dm)).add(c_3dm2).lo_hi()
                        A_u_lo = A_tot.lo() + cq_lo
                    else:
                        V_cb = C_tot.add(B_tot.mul_s(dm)).add(A_tot.mul_s(-dm * dm))
                        V_dm = V_cb.hi()
                        S_lo, S_hi = B_tot.add(A_tot.mul_s(-2.0 * dm)).lo_hi()
                        A_u_lo = A_tot.lo()
                    v_pos = fm_quad(A_u_lo, S_hi, 0.0, 0.0, hd)
                    v_neg = fm_quad(A_u_lo, -S_lo, 0.0, 0.0, hd)
                    val_ref = V_dm + (v_pos if v_pos >= v_neg else v_neg)
                    wra, wrb = w0 + w1 * dl, w0 + w1 * du
                    wr_lo, wr_hi = (wra, wrb) if wra <= wrb else (wrb, wra)
                    tw_lo, tw_hi = fm_mul(2.0 * aW_lo, 2.0 * aW_hi, wr_lo, wr_hi)
                    Sw_lo, Sw_hi = bW_lo - tw_hi, bW_hi - tw_lo
                    v_rem = -1e99
                    p_lo = max(0.0, dlt_lo)
                    if p_lo <= dlt_hi:
                        v_rem = fm_quad(aW_lo, Sw_hi, 0.0, p_lo, dlt_hi)
                    n_hi = min(0.0, dlt_hi)
                    if dlt_lo <= n_hi:
                        vr2 = fm_quad(aW_lo, -Sw_lo, 0.0, -n_hi, -dlt_lo)
                        if vr2 > v_rem:
                            v_rem = vr2
                    tot = val_ref + v_rem
                    if best_br is None or tot < best_br:
                        best_br = tot
                        best_vcb = V_cb
                        if ceiling is not None and best_br < ceiling:
                            break
                if cell_max is None or best_br > cell_max:
                    cell_max = best_br
                    if best_vcb is not None:
                        last_sens[0] = abs(best_vcb.g0) * hw[0]
                        last_sens[1] = abs(best_vcb.g1) * hw[1]
                        last_sens[2] = abs(best_vcb.g2) * hw[2]
                        last_sens[3] = abs(best_vcb.g3) * hw[3]
                if ceiling is not None and cell_max >= ceiling:
                    return cell_max
        return cell_max

    pts = [0.0]
    if 0.0 < q_lo < dmax_hi:
        pts.append(q_lo)
    if 0.0 < q_hi < dmax_hi and q_hi > q_lo + 1e-15:
        pts.append(q_hi)
    pts.append(dmax_hi)
    grid = []
    for s_i in range(len(pts) - 1):
        sa, sb = pts[s_i], pts[s_i + 1]
        if sa >= sb:
            continue
        cnt = 1 if (abs(sa - q_lo) < 1e-15 and abs(sb - q_hi) < 1e-15) else max(2, round(init_cells * (sb - sa) / dmax_hi))
        st = (sb - sa) / cnt
        for kk in range(cnt):
            grid.append((sa + st * kk, sb if kk == cnt - 1 else sa + st * (kk + 1)))

    if ceiling is not None:
        todo = [(dl, du, 0) for dl, du in reversed(grid)]
        splits = 0; worst = None
        while todo:
            dl, du, lv = todo.pop()
            val = eval_cell(dl, du)
            if val is None:
                continue
            if val < ceiling:
                worst = val if worst is None else max(worst, val)
                continue
            if splits >= max_splits or lv >= 8:
                return False, val, (0.5 * (dl + du), dl, du, tuple(last_sens))
            splits += 1; dm = 0.5 * (dl + du)
            todo.append((dm, du, lv + 1)); todo.append((dl, dm, lv + 1))
        return True, (worst if worst is not None else -1.0), splits
    else:
        heap = []
        for dl, du in grid:
            val = eval_cell(dl, du)
            if val is not None:
                heapq.heappush(heap, (-val, dl, du, 0))
        if not heap:
            return False, None, 0
        splits = 0
        while splits < max_splits:
            _, dl, du, lv = heap[0]
            if lv >= 7 or du - dl <= 2e-4:
                break
            heapq.heappop(heap); splits += 1; dm = 0.5 * (dl + du)
            for ac, bc in ((dl, dm), (dm, du)):
                vc = eval_cell(ac, bc)
                if vc is not None:
                    heapq.heappush(heap, (-vc, ac, bc, lv + 1))
            if not heap:
                return False, None, splits
        return True, -heap[0][0], splits


def solve_lp_float(cols_A, costs, b_rhs, return_farkas=False):
    m = len(b_rhs); n_orig = len(cols_A)
    def solve_lin(B_cols, rhs):
        M = [[B_cols[j][i] for j in range(m)] + [rhs[i]] for i in range(m)]
        for col in range(m):
            piv = max(range(col, m), key=lambda r: abs(M[r][col]))
            if abs(M[piv][col]) < 1e-13:
                return None
            if piv != col:
                M[col], M[piv] = M[piv], M[col]
            pv = M[col][col]; rc = M[col]
            for j in range(col, m + 1):
                rc[j] /= pv
            for r in range(m):
                if r != col:
                    fac = M[r][col]
                    if fac != 0.0:
                        rr = M[r]
                        for j in range(col, m + 1):
                            rr[j] -= fac * rc[j]
        return [M[i][m] for i in range(m)]

    def solve_lin_T(B_cols, c_B):
        M = [[B_cols[i][j] for j in range(m)] + [c_B[i]] for i in range(m)]
        for col in range(m):
            piv = max(range(col, m), key=lambda r: abs(M[r][col]))
            if abs(M[piv][col]) < 1e-13:
                return None
            if piv != col:
                M[col], M[piv] = M[piv], M[col]
            pv = M[col][col]; rc = M[col]
            for j in range(col, m + 1):
                rc[j] /= pv
            for r in range(m):
                if r != col:
                    fac = M[r][col]
                    if fac != 0.0:
                        rr = M[r]
                        for j in range(col, m + 1):
                            rr[j] -= fac * rc[j]
        return [M[i][m] for i in range(m)]

    def run_simplex(A_all, c_all, basis, max_iter=450):
        n_tot = len(A_all)
        for _ in range(max_iter):
            B_cols = [A_all[j] for j in basis]
            x_B = solve_lin(B_cols, b_rhs)
            if x_B is None:
                return None
            c_B = [c_all[j] for j in basis]
            y = solve_lin_T(B_cols, c_B)
            if y is None:
                return None
            best_rc = 1e-9; enter = -1
            for j in range(n_tot):
                if j in basis:
                    continue
                col_j = A_all[j]; rc = c_all[j]
                for i in range(m):
                    rc -= y[i] * col_j[i]
                if rc > best_rc:
                    best_rc = rc; enter = j
            if enter == -1:
                return sum(c_B[i] * x_B[i] for i in range(m)), y, basis, x_B
            d = solve_lin(B_cols, A_all[enter])
            if d is None:
                return None
            leave = -1; min_ratio = float("inf")
            for i in range(m):
                if d[i] > 1e-11:
                    ratio = max(0.0, x_B[i]) / d[i]
                    if ratio < min_ratio - 1e-13 or (abs(ratio - min_ratio) <= 1e-13 and basis[i] < basis[leave]):
                        min_ratio = ratio; leave = i
            if leave == -1:
                return None
            basis = list(basis); basis[leave] = enter
        return None

    A_p1 = list(cols_A); c_p1 = [0.0] * n_orig; basis_p1 = []
    for i in range(m):
        col = [0.0] * m; col[i] = 1.0 if b_rhs[i] >= 0.0 else -1.0
        A_p1.append(col); c_p1.append(-1.0); basis_p1.append(n_orig + i)
    r1 = run_simplex(A_p1, c_p1, basis_p1, max_iter=400)
    if r1 is None:
        return "FAIL", None
    val1, y1, bas1, _ = r1
    if val1 < -1e-7:
        return "INFEASIBLE", y1 if return_farkas else None
    bas2 = list(bas1)
    for pos in range(m):
        if bas2[pos] >= n_orig:
            B_cols = [A_p1[j] for j in bas2]; e_pos = [0.0] * m; e_pos[pos] = 1.0
            rv = solve_lin_T(B_cols, e_pos)
            if rv is None:
                return "FAIL", None
            swapped = False
            for j in range(n_orig):
                if j in bas2:
                    continue
                if abs(sum(rv[i] * cols_A[j][i] for i in range(m))) > 1e-9:
                    bas2[pos] = j; swapped = True; break
            if not swapped:
                return "FAIL", None
    r2 = run_simplex(cols_A, costs, bas2, max_iter=400)
    return ("OK", r2) if r2 is not None else ("FAIL", None)


def build_lp_at_ihigh(data, N_grid=16):
    mid = lambda b: 0.5 * (float(b.lo) + float(b.hi))
    x = mid(data["x"]); y = 1.0 - x; p = 0.5 / y; q = 1.0 - p; h = x / y
    j = mid(data["j"]); i_mid = mid(data["i"]); L = mid(data["L"]); T = float(data["T"])
    k_val = 4.0 * T; mu = j / (y * y); r = 2.0 * mu; s = (j - T) / (y * y * q); sig = s - r
    t = (T - i_mid + j) / (y * y * q); C = (h * L + (j - T) / (y * y) - t) / p
    alpha = float(data["alpha"]); dmax = float(data["dmax"].hi)
    use_U = data["use_U"]; f_lo = float(data["f_lo"]); kap_hi = float(data["kap_hi"])

    d_set = set()
    for a0, b0, cnt in ((0.0, min(q, dmax), N_grid // 2), (min(q, dmax), min(r, dmax), N_grid // 3), (min(r, dmax), dmax, N_grid // 2)):
        if b0 >= a0:
            for u in range(cnt + 1):
                d_set.add(a0 + (b0 - a0) * u / max(1, cnt))
    # Always include exact analytical peaks of M1 (high peak r, shifted high peak, low peak)
    w_pk = max(0.0, min(q, (s - 2.0 * k_val * p + 2.0 * (q - r)) / (2.0 * (1.0 + k_val))))
    for d_ex in (r, min(dmax, r + 0.016), max(0.0, q - w_pk), min(dmax, q)):
        if 0.0 <= d_ex <= dmax:
            d_set.add(d_ex)
    ds = sorted(d_set)
    cols_A = []; J_list, B_list, H2_list, F2_list = [], [], [], []
    for d_val in ds:
        w = max(0.0, q - d_val); tail = C * w - k_val * w * w
        lo_W = d_val / h; hi_W = min(1.0, (alpha / y - d_val) / h)
        if d_val > 0.0:
            hi_W = min(hi_W, (h - t + tail / d_val) / h)
        elif tail < 0.0:
            continue
        if hi_W < lo_W - 1e-12:
            continue
        hi_W = max(lo_W, hi_W)
        W_vals = [lo_W + (hi_W - lo_W) * u / 4.0 for u in range(5)]
        if lo_W < 0.5 < hi_W:
            W_vals.extend((0.5, 0.5 + 1e-9))
        V = d_val - r; H_val = (s - 2.0 * k_val * p) * w - k_val * w * w; G1 = r * sig + H_val - V * V
        for W_val in W_vals:
            in_U = 1.0 if W_val > 0.5 + 1e-12 else 0.0; not_U = 1.0 - in_U
            J_v = mu - d_val * W_val; JU_v = mu - d_val * in_U
            col = [1.0, V, W_val - L, G1, JU_v, h * d_val * W_val - t * d_val + tail]
            if use_U:
                col.append(s * not_U - mu - f_lo * JU_v)
                col.append((h * W_val - t) * not_U + kap_hi * JU_v)
            cols_A.append(col); J_list.append(J_v)
            B_list.append(d_val * abs(2.0 * W_val - 1.0) / r)
            H2_list.append(d_val * ((2.0 * W_val - 1.0) ** 2) / r); F2_list.append(W_val * W_val)
    n_sites = len(cols_A); n_ineq = 3 + (2 if use_U else 0); m_rows = 3 + n_ineq
    b_rhs = [1.0] + [0.0] * (m_rows - 1)
    for k_i in range(n_ineq):
        sl = [0.0] * m_rows; sl[3 + k_i] = -1.0; cols_A.append(sl)
    return cols_A, b_rhs, n_sites, n_ineq, J_list, B_list, H2_list, F2_list


def append_d_sites(data, d_vals, cols_A, n_sites, n_ineq, J_list, B_list, H2_list, F2_list):
    mid = lambda b: 0.5 * (float(b.lo) + float(b.hi))
    x = mid(data["x"]); y = 1.0 - x; p = 0.5 / y; q = 1.0 - p; h = x / y
    j = mid(data["j"]); i_mid = mid(data["i"]); L = mid(data["L"]); T = float(data["T"])
    k_val = 4.0 * T; mu = j / (y * y); r = 2.0 * mu; s = (j - T) / (y * y * q); sig = s - r
    t = (T - i_mid + j) / (y * y * q); C = (h * L + (j - T) / (y * y) - t) / p
    alpha = float(data["alpha"]); use_U = data["use_U"]; f_lo = float(data["f_lo"]); kap_hi = float(data["kap_hi"])
    slacks = cols_A[n_sites:]; site_cols = cols_A[:n_sites]; added = 0
    for d_val in d_vals:
        if d_val < 0.0 or d_val > float(data["dmax"].hi):
            continue
        w = max(0.0, q - d_val); tail = C * w - k_val * w * w
        lo_W = d_val / h; hi_W = min(1.0, (alpha / y - d_val) / h)
        if d_val > 0.0:
            hi_W = min(hi_W, (h - t + tail / d_val) / h)
        elif tail < 0.0:
            continue
        if hi_W < lo_W - 1e-12:
            continue
        hi_W = max(lo_W, hi_W)
        W_vals = [lo_W, hi_W, 0.5 * (lo_W + hi_W)]
        if lo_W < 0.5 < hi_W:
            W_vals.extend((0.5, 0.5 + 1e-9))
        V = d_val - r; H_val = (s - 2.0 * k_val * p) * w - k_val * w * w; G1 = r * sig + H_val - V * V
        for W_val in W_vals:
            in_U = 1.0 if W_val > 0.5 + 1e-12 else 0.0; not_U = 1.0 - in_U
            J_v = mu - d_val * W_val; JU_v = mu - d_val * in_U
            col = [1.0, V, W_val - L, G1, JU_v, h * d_val * W_val - t * d_val + tail]
            if use_U:
                col.append(s * not_U - mu - f_lo * JU_v)
                col.append((h * W_val - t) * not_U + kap_hi * JU_v)
            site_cols.append(col); J_list.append(J_v)
            B_list.append(d_val * abs(2.0 * W_val - 1.0) / r)
            H2_list.append(d_val * ((2.0 * W_val - 1.0) ** 2) / r); F2_list.append(W_val * W_val)
            added += 1
    cols_A[:] = site_cols + slacks
    return n_sites + added


def round_dual(y_dual, use_U, denom=2000):
    a0 = F(-y_dual[1]).limit_denominator(denom)
    e0 = F(-y_dual[2]).limit_denominator(denom)
    B = max(F(0), F(-y_dual[3]).limit_denominator(denom))
    K = max(F(0), F(-y_dual[4]).limit_denominator(denom))
    N = max(F(0), F(-y_dual[5]).limit_denominator(denom))
    U2p = max(F(0), F(-y_dual[6]).limit_denominator(denom)) if use_U else F(0)
    U5 = max(F(0), F(-y_dual[7]).limit_denominator(denom)) if use_U else F(0)
    return (a0, e0, B, K, N, U2p, U5)


def optimal_alpha1_float(c1, c2, bar_m, m_top):
    if m_top <= 0.0:
        return -c1 - 2.0 * c2 * bar_m
    if c2 <= 1e-12:
        return c1 * (m_top - 1.0) / (m_top + 1.0)
    def eval_dual(b):
        uL = max(-1.0, min(0.0, -(c1 + b) / (2.0 * c2)))
        uR = max(0.0, min(m_top, (c1 - b) / (2.0 * c2)))
        return max((-c1 * uL - c2 * uL * uL) - b * uL, (c1 * uR - c2 * uR * uR) - b * uR) + b * bar_m
    lo, hi = -c1 - 2.0 * c2, c1 + 2.0 * c2
    gr = (math.sqrt(5.0) - 1.0) / 2.0
    c = hi - gr * (hi - lo); d = lo + gr * (hi - lo)
    fc, fd = eval_dual(c), eval_dual(d)
    for _ in range(30):
        if fc < fd:
            hi, d, fd = d, c, fc; c = hi - gr * (hi - lo); fc = eval_dual(c)
        else:
            lo, c, fc = c, d, fd; d = lo + gr * (hi - lo); fd = eval_dual(d)
    return 0.5 * (lo + hi)


def f_str_list(vals):
    return [str(v) for v in vals]


# ============================================================================
# 4. CERTIFICADOR DE CAJA (EMITE REGISTRO EXACTO VERIFICADO EN FRACTION)
# ============================================================================

def try_certify_box(T, alpha, minorants, tangents, raw_box, stats, depth):
    data, reason = box_params(T, alpha, raw_box)
    if data is None:
        stats[reason] = stats.get(reason, 0) + 1
        return {"k": "alg", "r": reason}, None

    a0_m1 = find_m1_shifted(data, raw_box)
    if a0_m1 is not None:
        stats["m1_shifted"] = stats.get("m1_shifted", 0) + 1
        return {"k": "m1_shifted", "a0": str(a0_m1)}, None

    # Stage 1: pure (x, z) pre-split if midpoint itself dies to m1_shifted or momento_puro!
    dx = raw_box[0][1] - raw_box[0][0]
    dz = raw_box[1][1] - raw_box[1][0]
    dL = data["L"].hi - data["L"].lo
    if dx > F(1, 256) or dz > F(1, 32):
        mx = (raw_box[0][0] + raw_box[0][1]) / 2
        mz = (raw_box[1][0] + raw_box[1][1]) / 2
        pt_xz = ((mx, mx), (mz, mz), (F(1, 25), I_BCL), (F(0), F(1)))
        d_pt, _ = box_params(T, alpha, pt_xz)
        if d_pt is None or find_m1_shifted(d_pt, pt_xz) is not None:
            return None, (0, 1)
    if dx > F(1, 40) or dz > F(1, 6):
        return None, (0, 1)
    if dL > F(1, 4):
        return None, (3,)

    cf = build_cbox_f_direct(data, raw_box)
    cols_A, b_rhs, n_sites, n_ineq, J_list, B_list, H2_list, F2_list = build_lp_at_ihigh(data, N_grid=16)
    if n_sites == 0:
        ok0, _, _ = eval_dual_float(data, cf, (0.0,) * 7, (0.0,) * 4, ceiling=None, init_cells=12, max_splits=8)
        if not ok0:
            cdata = build_cbox(data, raw_box)
            ok_e, _, _ = eval_dual_exact(data, cdata, (F(0),) * 7, (F(0),) * 4, ceiling=None, init_cells=12, max_splits=8)
            if not ok_e:
                stats["no_sites"] = stats.get("no_sites", 0) + 1
                return {"k": "alg", "r": "no_sites"}, None
        return None, None

    # 1) Farkas with up to 4 cutting-plane rounds
    best_sens = None
    best_sens_val = 1e9
    for cp in range(4):
        st_J, res_J = solve_lp_float(cols_A, J_list + [0.0] * n_ineq, b_rhs, return_farkas=True)
        if st_J != "INFEASIBLE" or res_J is None:
            break
        y = res_J
        df = (-y[1], -y[2], max(0.0, -y[3]), max(0.0, -y[4]), max(0.0, -y[5]),
              max(0.0, -y[6]) if data["use_U"] else 0.0, max(0.0, -y[7]) if data["use_U"] else 0.0)
        ok_f, vf_f, info_f = eval_dual_float(data, cf, df, (0.0,) * 4, ceiling=-1e-10, init_cells=12, max_splits=28)
        if ok_f:
            cdata = build_cbox(data, raw_box)
            for den in (2000, 20000, 100000):
                farkas = round_dual(y, data["use_U"], denom=den)
                ok_e, _, _ = eval_dual_exact(data, cdata, farkas, (F(0),) * 4, ceiling=F(0), init_cells=4, max_splits=48)
                if ok_e:
                    stats["farkas"] = stats.get("farkas", 0) + 1
                    return {"k": "farkas", "d": f_str_list(farkas)}, None
        if isinstance(info_f, tuple) and len(info_f) >= 4 and vf_f < best_sens_val:
            best_sens_val = vf_f
            best_sens = info_f[3]
        if isinstance(info_f, tuple) and cp < 3 and vf_f < 0.0015:
            ns_new = append_d_sites(data, (info_f[0], info_f[1], info_f[2]), cols_A, n_sites, n_ineq, J_list, B_list, H2_list, F2_list)
            if ns_new == n_sites:
                break
            n_sites = ns_new
        else:
            break

    # If box straddles feasibility boundary (midpoint infeasible by tiny margin, box feasible at corner),
    # shift G1 by the exact box half-width sig_hw = r.hi*(sig.hi-sig.lo)/2 so the LP optimizes at sig.hi
    # instead of picking a singular huge B multiplier at sig_mid ≈ 0!
    sig_hw = float(data["r"].hi * (data["sig"].hi - data["sig"].lo) / 2)
    if st_J == "INFEASIBLE":
        # First try relaxing G1 by sig_hw; if still infeasible (M3/M5 boundary!), relax ALL inequality rows 3..m-1!
        m_rows = len(b_rhs)
        for mode_r, eps_rel in (
            ("G1", max(1e-5, sig_hw)),
            ("G1", max(1e-4, 2.0 * sig_hw)),
            ("ALL", max(1e-4, sig_hw)),
            ("ALL", 1.5e-3),
            ("ALL", 8e-3),
        ):
            cols_rel = [list(c) for c in cols_A]
            if mode_r == "G1":
                for idx_c in range(n_sites):
                    cols_rel[idx_c][3] += eps_rel
            else:
                for idx_c in range(n_sites):
                    for r_i in range(3, m_rows):
                        cols_rel[idx_c][r_i] += eps_rel
            st_rel, res_rel = solve_lp_float(cols_rel, J_list + [0.0] * n_ineq, b_rhs)
            if st_rel == "OK":
                cols_A = cols_rel
                st_J, res_J = st_rel, res_rel
                break
    elif data["sig"].lo < 0 < data["sig"].hi and sig_hw > 1e-6:
        cols_rel = [list(c) for c in cols_A]
        for idx_c in range(n_sites):
            cols_rel[idx_c][3] += sig_hw
        st_rel, res_rel = solve_lp_float(cols_rel, J_list + [0.0] * n_ineq, b_rhs)
        if st_rel == "OK":
            cols_A = cols_rel
            st_J, res_J = st_rel, res_rel
    if st_J != "OK":
        return None, None

    val_J, y_J, _, _ = res_J
    df_J = (-y_J[1], -y_J[2], max(0.0, -y_J[3]), max(0.0, -y_J[4]), max(0.0, -y_J[5]),
            max(0.0, -y_J[6]) if data["use_U"] else 0.0, max(0.0, -y_J[7]) if data["use_U"] else 0.0)
    ok_jf, Jtop_f, _ = eval_dual_float(data, cf, df_J, (1.0, 0.0, 0.0, 0.0), ceiling=None, init_cells=12, max_splits=14)
    if not ok_jf or Jtop_f < -1e-7:
        cdata = build_cbox(data, raw_box)
        dj = round_dual(y_J, data["use_U"], 10000)
        ok_je, Jtop_e, _ = eval_dual_exact(data, cdata, dj, (F(1), F(0), F(0), F(0)), ceiling=None, init_cells=12, max_splits=16)
        if not ok_je or Jtop_e < 0:
            stats["farkas"] = stats.get("farkas", 0) + 1
            return {"k": "farkas_J", "d": f_str_list(dj)}, None
        return None, None

    if data["s"].lo <= 0 or float(data["dmax"].hi) <= 2.0 * Jtop_f or Jtop_f > 0.05:
        return None, None

    # 2) Fast jb_cubic check (kills feasible non-core boxes in 1 ms without contrast!)
    if float(data["r"].lo) > 6.0 * Jtop_f:
        st_B, res_B = solve_lp_float(cols_A, B_list + [0.0] * n_ineq, b_rhs)
        if st_B == "OK":
            y_B = res_B[1]
            df_B = (-y_B[1], -y_B[2], max(0.0, -y_B[3]), max(0.0, -y_B[4]), max(0.0, -y_B[5]),
                    max(0.0, -y_B[6]) if data["use_U"] else 0.0, max(0.0, -y_B[7]) if data["use_U"] else 0.0)
            ok_bf, Btop_f, _ = eval_dual_float(data, cf, df_B, (0.0, 1.0, 0.0, 0.0), ceiling=None, init_cells=12, max_splits=10)
            if ok_bf and Btop_f >= 0.0:
                # Quick float test of jb_cubic
                J_q = F(Jtop_f * 1.01).limit_denominator(10000)
                B_q = F(Btop_f * 1.01).limit_denominator(10000)
                if verify_jb_cubic_exact(data, tangents, J_q, B_q, pieces=16):
                    cdata = build_cbox(data, raw_box)
                    dj = round_dual(y_J, data["use_U"], 2000)
                    db_b = round_dual(y_B, data["use_U"], 2000)
                    ok_je, Jtop_e, _ = eval_dual_exact(data, cdata, dj, (F(1), F(0), F(0), F(0)), ceiling=None, init_cells=6, max_splits=20)
                    ok_be, Btop_e, _ = eval_dual_exact(data, cdata, db_b, (F(0), F(1), F(0), F(0)), ceiling=None, init_cells=6, max_splits=16)
                    if ok_je and ok_be and verify_jb_cubic_exact(data, tangents, Jtop_e, Btop_e, pieces=16):
                        stats["jb_cubic"] = stats.get("jb_cubic", 0) + 1
                        return {"k": "jb_cubic", "dJ": f_str_list(dj), "dB": f_str_list(db_b)}, None

    # 3) contrast_hull (CBox + M2+ + M5 + ConcaveHull + exact m-convexity)
    x_lo, x_hi = float(data["x"].lo), float(data["x"].hi)
    y_lo, y_hi = float(data["y"].lo), float(data["y"].hi)
    xy_lo, xy_hi = float(data["xy"].lo), float(data["xy"].hi)
    r_lo, r_hi = float(data["r"].lo), float(data["r"].hi)
    s_lo, s_hi = float(data["s"].lo), float(data["s"].hi)
    sig_hi = float(data["sig"].hi)
    L_lo, L_hi = float(data["L"].lo), float(data["L"].hi)
    a_up = float(max(F(0), (data["i"] - data["j"]).hi))
    P_cap = float(min(R_BCL / 2, (data["i"] + data["xy"] * data["L"]).hi))
    dmax_f = float(data["dmax"].hi)
    deg_cost = float(alpha * data["x"].hi / 2)
    mean_lo = 2.0 * L_lo - 1.0
    mean_m = L_lo + L_hi - 1.0
    cP_f = cf["ci"].add(cf["cxy"].mul(cf["cL"]))
    crho_f = cP_f.mul_s(2.0)
    cmean_f = cf["cL"].mul_s(2.0).add_s(-1.0)
    use_conv = (data["dmax"].hi >= data["r"].hi)

    cands = []
    for m_idx, (A_f, b_f, gam_f, _) in enumerate(minorants):
        if gam_f > F(1, 8):
            continue
        A_m, b_m, gam_m = float(A_f), float(b_f), float(gam_f)
        lam = 1.0 - 8.0 * gam_m
        price = max(0.0, P_cap - b_m)
        mtop0 = sig_hi / (s_lo if sig_hi >= 0.0 else s_hi)
        sc = price * y_hi * max(0.0, 1.0 - 2.0 * L_lo + 2.0 * max(0.0, mtop0)) - A_m + y_hi * y_hi * (1.0 + lam) * Jtop_f
        cands.append((sc, m_idx, A_f, b_f, gam_f))
    cands.sort(key=lambda t: t[0])

    # Try at most 2 minorants: best gam==0 (max lam=1 contrast) FIRST, then best-score minorant!
    gam0_cands = [c for c in cands if c[4] == F(0)]
    chosen = []
    if gam0_cands:
        chosen.append(gam0_cands[0])
    if cands[0] not in chosen:
        chosen.append(cands[0])
    elif len(cands) > 1 and cands[1] not in chosen:
        chosen.append(cands[1])
    for _, m_idx, A_f, b_f, gam_f in chosen:
        A_m, b_m, gam_m = float(A_f), float(b_f), float(gam_f)
        lam = 1.0 - 8.0 * gam_m
        price = max(0.0, P_cap - b_m)
        eta_f = cf["cx"].sq().mul_s(gam_m).sub(cf["cx"].mul(cf["cy"].mul_s(0.5).sub(crho_f)).mul_s(0.5 * lam)).lo()
        xi_f = cf["cxy"].mul_s(lam).lo()

        n_bands = 2
        float_plan = []
        plan_ok = True
        for b_idx in range(n_bands):
            m0_f = Jtop_f * b_idx / n_bands
            m1_f = Jtop_f * (b_idx + 1) / n_bands
            u_hi = sig_hi / (s_lo if sig_hi >= 0.0 else s_hi)
            if data["use_U"]:
                num = sig_hi - 2.0 * float(data["f_lo"]) * m0_f
                u_hi = min(u_hi, num / (s_lo if num >= 0.0 else s_hi))
            if mean_lo > u_hi:
                float_plan.append(("empty",))
                continue

            v_f = max(0.0, r_lo - 2.0 * m1_f - 4.0 * min(Jtop_f, val_J))
            c1_hi = price * y_hi; c2_lo = gam_m * y_lo * y_lo
            a1_f = optimal_alpha1_float(c1_hi, c2_lo, mean_m, min(1.0, u_hi))
            mt_c = min(1.0, u_hi); uL_hi = min(0.0, mt_c)
            if c2_lo > 0.0:
                uL = max(-1.0, min(uL_hi, -(c1_hi + a1_f) / (2.0 * c2_lo)))
                a0_h = -c2_lo * uL * uL - (c1_hi + a1_f) * uL
            else:
                a0_h = max(-(c1_hi + a1_f) * (-1.0), -(c1_hi + a1_f) * uL_hi)
            if mt_c > 0.0:
                if c2_lo > 0.0:
                    uR = max(0.0, min(mt_c, (c1_hi - a1_f) / (2.0 * c2_lo)))
                    aR = -c2_lo * uR * uR + (c1_hi - a1_f) * uR
                else:
                    aR = max(0.0, (c1_hi - a1_f) * mt_c)
                if aR > a0_h:
                    a0_h = aR

            base_const_cf = (
                cf["cxy"].mul(cf["cL"]).mul_s(0.5 * (1.0 + lam))
                .add(cf["cy"].mul(crho_f).mul(cmean_f).mul_s(0.5 * lam))
                .add(cmean_f.mul_s(a1_f)).add_s(a0_h - A_m)
            )
            band_ok = False
            modes_try = ("hminus",) if depth < 36 else ("hminus", "Bx")
            cp_lim = 1 if depth < 32 else 2
            sp_lim = 12 if depth < 24 else 20
            for mode in modes_try:
                m_mid = 0.5 * (m0_f + m1_f); D_mid = r_hi * (1.0 - 2.0 * m_mid / dmax_f)
                cJ_mid = deg_cost / r_lo + y_hi * y_hi * (1.0 + lam) + 4.0 * xy_hi * v_f / D_mid
                cB_mid = price * x_hi
                if mode == "hminus":
                    cJ_mid += lam * a_up / r_lo; cB_mid += lam * a_up * 0.5
                else:
                    cJ_mid += lam * deg_cost / r_lo
                for cp_b in range(cp_lim):
                    obj = [cJ_mid * J_list[u] + cB_mid * B_list[u] - eta_f * H2_list[u] - xi_f * F2_list[u] for u in range(n_sites)]
                    st_b, res_b = solve_lp_float(cols_A, obj + [0.0] * n_ineq, b_rhs)
                    if st_b != "OK":
                        break
                    # Quick midpoint screen: if LP optimal + base_const midpoint >= +0.0005, skip float dual!
                    U_mid = r_lo - 2.0 * m_mid
                    m_term_mid = ((1.0 + lam) if mode == "Bx" else 1.0) * min(0.0, 2.0 * a_up - deg_cost) * m_mid / r_lo
                    c_mid_val = base_const_cf.val - cf["cxy"].val * (4.0 * v_f * U_mid - 2.0 * v_f * v_f) / (4.0 * D_mid) + m_term_mid
                    if res_b[0] + c_mid_val > 0.0005:
                        break
                    yb = res_b[1]
                    dfb = (-yb[1], -yb[2], max(0.0, -yb[3]), max(0.0, -yb[4]), max(0.0, -yb[5]),
                           max(0.0, -yb[6]) if data["use_U"] else 0.0, max(0.0, -yb[7]) if data["use_U"] else 0.0)
                    eps_m = (m0_f, m1_f) if use_conv else ((m0_f, m1_f),)
                    ep_ok = True; viol_info = None
                    for ep in eps_m:
                        meD, meU, meL = (ep, ep, ep) if use_conv else (ep[0], ep[1], ep[0])
                        D_e = r_hi * (1.0 - 2.0 * meD / dmax_f); U_e = r_lo - 2.0 * meU
                        c_e = base_const_cf.add(cf["cxy"].mul_s(-(4.0 * v_f * U_e - 2.0 * v_f * v_f) / (4.0 * D_e)))
                        cJ_e = deg_cost / r_lo + y_hi * y_hi * (1.0 + lam) + 4.0 * xy_hi * v_f / D_e
                        cB_e = price * x_hi
                        if mode == "hminus":
                            cJ_e += lam * a_up / r_lo; cB_e += lam * a_up * 0.5
                            c_e = c_e.add_s(min(0.0, 2.0 * a_up - deg_cost) * meL / r_lo)
                        else:
                            cJ_e += lam * deg_cost / r_lo
                            c_e = c_e.add_s((1.0 + lam) * min(0.0, 2.0 * a_up - deg_cost) * meL / r_lo)
                        ok_ef, vf_e, inf_e = eval_dual_float(data, cf, dfb, (cJ_e, cB_e, eta_f, xi_f), ceiling=-1e-6, extra_cf=c_e, init_cells=12, max_splits=sp_lim)
                        if not ok_ef:
                            ep_ok = False
                            if isinstance(inf_e, tuple):
                                if len(inf_e) >= 4 and vf_e < best_sens_val:
                                    best_sens_val = vf_e
                                    best_sens = inf_e[3]
                                if vf_e < 0.0015:
                                    viol_info = inf_e
                            break
                    if ep_ok:
                        band_ok = True
                        float_plan.append(("band", v_f, a1_f, mode, yb))
                        break
                    if viol_info is not None and cp_b + 1 < cp_lim:
                        ns_new = append_d_sites(data, (viol_info[0],), cols_A, n_sites, n_ineq, J_list, B_list, H2_list, F2_list)
                        if ns_new == n_sites:
                            break
                        n_sites = ns_new
                    else:
                        break
                if band_ok:
                    break
            if not band_ok:
                plan_ok = False
                break

        if plan_ok:
            cdata = build_cbox(data, raw_box)
            dj = round_dual(y_J, data["use_U"], 2000)
            ok_je, Jtop, _ = eval_dual_exact(data, cdata, dj, (F(1), F(0), F(0), F(0)), ceiling=None, init_cells=6, max_splits=20)
            if not ok_je or Jtop < 0:
                stats["farkas"] = stats.get("farkas", 0) + 1
                return {"k": "farkas_J", "d": f_str_list(dj)}, None
            if data["dmax"].hi <= 2 * Jtop:
                continue
            exact_ok = True
            cert_bands = []
            for b_idx, step in enumerate(float_plan):
                m0 = Jtop * b_idx / n_bands
                m1 = Jtop * (b_idx + 1) / n_bands
                if step[0] == "empty":
                    u_e = data["sig"].hi / (data["s"].lo if data["sig"].hi >= 0 else data["s"].hi)
                    if data["use_U"]:
                        num = data["sig"].hi - 2 * data["f_lo"] * m0
                        u_e = min(u_e, num / (data["s"].lo if num >= 0 else data["s"].hi))
                    if 2 * data["L"].lo - 1 > u_e:
                        cert_bands.append({"e": True})
                        continue
                    exact_ok = False
                    break
                _, v_f, a1_f, mode, yb = step
                v_lin = F(v_f).limit_denominator(2000)
                alpha1 = F(a1_f).limit_denominator(2000)
                b_cert = None
                for den in (2000, 20000):
                    db = round_dual(yb, data["use_U"], den)
                    if verify_contrast_band_exact(data, cdata, A_f, b_f, gam_f, m0, m1, v_lin, alpha1, mode, db):
                        b_cert = {"v": str(v_lin), "a1": str(alpha1), "m": mode, "d": f_str_list(db)}
                        break
                if b_cert is None:
                    exact_ok = False
                    break
                cert_bands.append(b_cert)
            if exact_ok:
                stats["contrast"] = stats.get("contrast", 0) + 1
                return {"k": "contrast", "dJ": f_str_list(dj), "mi": m_idx, "b": cert_bands}, None
    if best_sens is not None and max(best_sens) > 1e-12:
        pw = (4.0, 1.0, 8.0, 2.0)
        p_sc = [float(raw_box[k][1] - raw_box[k][0]) * pw[k] for k in range(4)]
        p_max = max(p_sc)
        elig = [k for k in range(4) if p_sc[k] >= 0.25 * p_max]
        return None, (max(elig, key=lambda k: best_sens[k]),)
    return None, None


def generate_subtree(T, root_box, time_limit=24.0, ckpt_path=None):
    alpha = alpha_cap(T)
    minorants = build_minorants(T)
    tangents = build_tangents(T)
    t0 = time.perf_counter()
    if ckpt_path and Path(ckpt_path).is_file():
        ck = json.loads(Path(ckpt_path).read_text("utf-8"))
        assert ck["T"] == str(T) and ck["root"] == [[str(v) for v in p] for p in root_box]
        events = ck["events"]
        stack = [(tuple((F(a), F(b)) for a, b in item[0]), item[1]) for item in ck["stack"]]
        stats = ck["stats"]
        nodes = ck["nodes"]
        leaves = ck["leaves"]
        max_d = ck["max_depth"]
        elapsed_prev = ck.get("dt_s", 0.0)
    else:
        events = []
        stack = [(root_box, 0)]
        stats = {}
        nodes = leaves = max_d = 0
        elapsed_prev = 0.0

    phys_w = (F(4), F(1), F(4), F(2))
    while stack and time.perf_counter() - t0 < time_limit:
        box, depth = stack.pop()
        nodes += 1
        if depth > max_d:
            max_d = depth
        cert, ha = try_certify_box(T, alpha, minorants, tangents, box, stats, depth)
        if cert is not None:
            leaves += 1
            events.append(cert)
        else:
            cand_ax = ha if ha else (0, 1, 2, 3)
            ax = max(cand_ax, key=lambda k: (box[k][1] - box[k][0]) * phys_w[k])
            events.append(["S", ax])
            lo, hi = box[ax]
            mid = (lo + hi) / 2
            bl = list(box); bl[ax] = (lo, mid)
            br = list(box); br[ax] = (mid, hi)
            stack.append((tuple(br), depth + 1))
            stack.append((tuple(bl), depth + 1))
    dt = time.perf_counter() - t0
    res = dict(
        T=str(T), alpha=str(alpha), complete=(len(stack) == 0), pending=len(stack),
        dt_s=round(elapsed_prev + dt, 3), dt_run_s=round(dt, 3),
        nodes=nodes, leaves=leaves, max_depth=max_d, stats=stats,
        root=[[str(v) for v in p] for p in root_box],
        minorants=[[str(v) for v in row] for row in minorants],
        events=events,
    )
    if ckpt_path and not res["complete"]:
        ck_out = dict(res)
        ck_out["stack"] = [[[[str(v) for v in p] for p in bx], dp] for bx, dp in stack]
        Path(ckpt_path).write_text(json.dumps(ck_out, separators=(",", ":")), encoding="utf-8")
    elif ckpt_path and res["complete"] and Path(ckpt_path).is_file():
        Path(ckpt_path).unlink()
    return res


_W_CACHE = {}


def _init_worker(T_str):
    T = F(T_str)
    _W_CACHE["T"] = T
    _W_CACHE["alpha"] = alpha_cap(T)
    _W_CACHE["minorants"] = build_minorants(T)
    _W_CACHE["tangents"] = build_tangents(T)


def _worker_solve_subbox(task):
    T_str, box_strs, deadline, base_depth, root_w_strs = task
    if _W_CACHE.get("T") != F(T_str):
        _init_worker(T_str)
    T = _W_CACHE["T"]
    alpha = _W_CACHE["alpha"]
    minorants = _W_CACHE["minorants"]
    tangents = _W_CACHE["tangents"]
    box0 = tuple((F(a), F(b)) for a, b in box_strs)
    phys_w = (F(4), F(1), F(4), F(2))
    events = []
    stack = [(box0, base_depth)]
    stats = {}
    nodes = leaves = 0
    max_d = base_depth
    while stack and time.time() < deadline:
        box, depth = stack.pop()
        nodes += 1
        if depth > max_d:
            max_d = depth
        cert, ha = try_certify_box(T, alpha, minorants, tangents, box, stats, depth)
        if cert is not None:
            leaves += 1
            events.append(cert)
        else:
            cand_ax = ha if ha else (0, 1, 2, 3)
            ax = max(cand_ax, key=lambda k: (box[k][1] - box[k][0]) * phys_w[k])
            events.append(["S", ax])
            lo, hi = box[ax]
            mid = (lo + hi) / 2
            bl = list(box); bl[ax] = (lo, mid)
            br = list(box); br[ax] = (mid, hi)
            stack.append((tuple(br), depth + 1))
            stack.append((tuple(bl), depth + 1))
    rem_boxes = []
    while stack:
        bx, dp = stack.pop()
        events.append(["P", len(rem_boxes)])
        rem_boxes.append(([[str(v) for v in p] for p in bx], dp))
    return dict(
        complete=(len(rem_boxes) == 0), pending=len(rem_boxes), nodes=nodes, leaves=leaves,
        max_depth=max_d, stats=stats, events=events, rem_boxes=rem_boxes,
    )


def build_parallel_frontier(T, root_box, target_tasks=48):
    """Do cheap algebraic pre-splitting on main thread to produce ~target_tasks live subboxes
    while preserving an EXACT pre-order binary tree skeleton with placeholders ("SLOT", idx)!
    """
    alpha = alpha_cap(T)
    phys_w = (F(4), F(1), F(4), F(2))
    # BFS split until we have >= target_tasks live leaves!
    # Tree node: [box, depth, cert_or_None, ax_or_None, left, right]
    root_node = [root_box, 0, None, None, None, None]
    live = [root_node]
    alg_stats = {}

    def try_fast_alg(bx):
        data, reason = box_params(T, alpha, bx)
        if data is None:
            alg_stats[reason] = alg_stats.get(reason, 0) + 1
            return {"k": "alg", "r": reason}, None
        a0 = find_m1_shifted(data, bx)
        if a0 is not None:
            alg_stats["m1_shifted"] = alg_stats.get("m1_shifted", 0) + 1
            return {"k": "m1_shifted", "a0": str(a0)}, None
        dx = bx[0][1] - bx[0][0]; dz = bx[1][1] - bx[1][0]; dL = data["L"].hi - data["L"].lo
        if dx > F(1, 256) or dz > F(1, 32):
            mx = (bx[0][0] + bx[0][1]) / 2; mz = (bx[1][0] + bx[1][1]) / 2
            pt_xz = ((mx, mx), (mz, mz), (F(1, 25), I_BCL), (F(0), F(1)))
            d_pt, _ = box_params(T, alpha, pt_xz)
            if d_pt is None or find_m1_shifted(d_pt, pt_xz) is not None:
                return None, (0, 1)
        if dx > F(1, 100) or dz > F(1, 8):
            return None, (0, 1)
        if dL > F(1, 8):
            return None, (3,)
        return None, (0, 1, 2, 3)

    while live and len(live) < target_tasks:
        # Pop widest live node by physical weighted width
        live.sort(key=lambda nd: sum(float((nd[0][k][1] - nd[0][k][0]) * phys_w[k]) for k in range(4)))
        nd = live.pop()
        cert, ha = try_fast_alg(nd[0])
        if cert is not None:
            nd[2] = cert
            continue
        bx, dp = nd[0], nd[1]
        ax = max(ha, key=lambda k: (bx[k][1] - bx[k][0]) * phys_w[k])
        lo, hi = bx[ax]; mid = (lo + hi) / 2
        bl = list(bx); bl[ax] = (lo, mid)
        br = list(bx); br[ax] = (mid, hi)
        nd[3] = ax
        nd[4] = [tuple(bl), dp + 1, None, None, None, None]
        nd[5] = [tuple(br), dp + 1, None, None, None, None]
        # Check children immediately with fast alg!
        for ch in (nd[4], nd[5]):
            c_ch, _ = try_fast_alg(ch[0])
            if c_ch is not None:
                ch[2] = c_ch
            else:
                live.append(ch)
    return root_node, live, alg_stats


def _verify_tree_balance(events, root_box):
    """Exact O(N) pre-order stack check verifying zero placeholders and exact partition."""
    stack = [root_box]
    leaves = 0
    for ev in events:
        assert stack, "Extra event after tree completion"
        bx = stack.pop()
        if isinstance(ev, list):
            assert ev[0] == "S" and ev[1] in (0, 1, 2, 3), f"Invalid event: {ev}"
            ax = ev[1]
            lo, hi = bx[ax]
            mid = (lo + hi) / 2
            bl = list(bx); bl[ax] = (lo, mid)
            br = list(bx); br[ax] = (mid, hi)
            stack.append(tuple(br))
            stack.append(tuple(bl))
        else:
            assert isinstance(ev, dict) and "k" in ev
            leaves += 1
    assert not stack, f"Unclosed tree with {len(stack)} remaining boxes"
    return leaves


def _expand_pending_for_parallel(T, root_w, base_events, pending_boxes, target_tasks):
    """If fewer than target_tasks pending boxes remain, split the widest ones in-place
    so all workers stay saturated, preserving exact pre-order topology."""
    if not pending_boxes or len(pending_boxes) >= target_tasks:
        return base_events, pending_boxes
    phys_w = (F(4), F(1), F(4), F(2))
    # Map old slot idx -> replacement event list referencing new_pending indices
    # Start with each old slot as a mini-tree node: [box_tuple, depth, ax_or_None, left, right]
    roots = []
    live = []
    for bx_s, dp in pending_boxes:
        bx = tuple((F(a), F(b)) for a, b in bx_s)
        nd = [bx, dp, None, None, None]
        roots.append(nd)
        live.append(nd)
    while live and len(live) < target_tasks:
        live.sort(key=lambda nd: sum(float((nd[0][k][1] - nd[0][k][0]) * phys_w[k]) for k in range(4)))
        nd = live.pop()
        bx, dp = nd[0], nd[1]
        ax = max((0, 1, 2, 3), key=lambda k: (bx[k][1] - bx[k][0]) * phys_w[k])
        lo, hi = bx[ax]; mid = (lo + hi) / 2
        bl = list(bx); bl[ax] = (lo, mid)
        br = list(bx); br[ax] = (mid, hi)
        nd[2] = ax
        nd[3] = [tuple(bl), dp + 1, None, None, None]
        nd[4] = [tuple(br), dp + 1, None, None, None]
        live.append(nd[3])
        live.append(nd[4])
    new_pending = []
    slot_repl = {}

    def emit_mini(nd, out):
        if nd[2] is not None:
            out.append(["S", nd[2]])
            emit_mini(nd[3], out)
            emit_mini(nd[4], out)
        else:
            out.append(["P", len(new_pending)])
            new_pending.append(([[str(v) for v in p] for p in nd[0]], nd[1]))

    for idx, r_nd in enumerate(roots):
        frag = []
        emit_mini(r_nd, frag)
        slot_repl[idx] = frag

    new_events = []
    for ev in base_events:
        if isinstance(ev, list) and ev[0] == "P":
            new_events.extend(slot_repl[ev[1]])
        else:
            new_events.append(ev)
    return new_events, new_pending


def generate_parallel(T, root_box, time_limit=23.0, workers=None, ckpt_path=None):
    t0 = time.perf_counter()
    alpha = alpha_cap(T)
    minorants = build_minorants(T)
    n_workers = workers or max(1, min(12, os.cpu_count() or 4))
    root_w = tuple(root_box[k][1] - root_box[k][0] for k in range(4))
    root_w_strs = [str(v) for v in root_w]
    root_strs = [[str(v) for v in p] for p in root_box]

    if ckpt_path and Path(ckpt_path).is_file():
        ck = json.loads(Path(ckpt_path).read_text("utf-8"))
        assert ck["T"] == str(T) and ck["root"] == root_strs, "Checkpoint mismatch!"
        base_events = ck["events"]
        pending_boxes = ck["pending_boxes"]
        total_nodes = ck["nodes"]
        total_leaves = ck["leaves"]
        max_d = ck["max_depth"]
        stats = dict(ck["stats"])
        elapsed_prev = ck.get("dt_s", 0.0)
        # Re-expand pending boxes if too few to saturate workers
        base_events, pending_boxes = _expand_pending_for_parallel(
            T, root_w, base_events, pending_boxes, target_tasks=max(24, n_workers * 3)
        )
    else:
        root_node, live, alg_stats = build_parallel_frontier(T, root_box, target_tasks=max(32, n_workers * 6))
        base_events = []
        pending_boxes = []
        total_nodes = 0
        total_leaves = 0
        max_d = 0
        stats = dict(alg_stats)
        elapsed_prev = 0.0
        live_map = {id(nd): i for i, nd in enumerate(live)}

        def emit_init(nd):
            nonlocal total_nodes, total_leaves, max_d
            if nd[2] is not None:
                total_nodes += 1
                total_leaves += 1
                max_d = max(max_d, nd[1])
                base_events.append(nd[2])
                return
            if nd[3] is not None:
                total_nodes += 1
                base_events.append(["S", nd[3]])
                emit_init(nd[4])
                emit_init(nd[5])
                return
            slot_id = len(pending_boxes)
            pending_boxes.append(([[str(v) for v in p] for p in nd[0]], nd[1]))
            base_events.append(["P", slot_id])

        emit_init(root_node)

    # Dispatch all pending_boxes in parallel (deepest-first so active subtrees close cleanly without fanout)
    deadline = time.time() + time_limit
    order = sorted(range(len(pending_boxes)), key=lambda idx: -pending_boxes[idx][1])
    tasks = [(str(T), pending_boxes[idx][0], deadline, pending_boxes[idx][1], root_w_strs) for idx in order]
    results = [None] * len(pending_boxes)
    if tasks:
        with ProcessPoolExecutor(
            max_workers=n_workers, initializer=_init_worker, initargs=(str(T),)
        ) as ex:
            for pos, r in enumerate(ex.map(_worker_solve_subbox, tasks)):
                results[order[pos]] = r

    # Splice results into base_events, remapping any remaining ["P", k] placeholders!
    final_events = []
    new_pending = []
    for ev in base_events:
        if isinstance(ev, list) and ev[0] == "P":
            r = results[ev[1]]
            total_nodes += r["nodes"]
            total_leaves += r["leaves"]
            max_d = max(max_d, r["max_depth"])
            for k, v in r["stats"].items():
                stats[k] = stats.get(k, 0) + v
            for sev in r["events"]:
                if isinstance(sev, list) and sev[0] == "P":
                    g_idx = len(new_pending)
                    new_pending.append(r["rem_boxes"][sev[1]])
                    final_events.append(["P", g_idx])
                else:
                    final_events.append(sev)
        else:
            final_events.append(ev)

    dt = time.perf_counter() - t0
    is_complete = (len(new_pending) == 0)
    total_nodes = len(final_events) - len(new_pending)
    if is_complete:
        checked_leaves = _verify_tree_balance(final_events, root_box)
        assert checked_leaves == total_leaves, f"Leaf count mismatch: {checked_leaves} != {total_leaves}"

    res = dict(
        T=str(T), alpha=str(alpha), complete=is_complete, pending=len(new_pending),
        workers=n_workers, n_tasks=len(tasks),
        dt_s=round(elapsed_prev + dt, 3), dt_run_s=round(dt, 3),
        nodes=total_nodes, leaves=total_leaves, max_depth=max_d, stats=stats,
        root=root_strs,
        minorants=[[str(v) for v in row] for row in minorants],
        events=final_events,
    )
    if ckpt_path and not is_complete:
        ck_out = dict(res)
        ck_out["pending_boxes"] = new_pending
        Path(ckpt_path).write_text(json.dumps(ck_out, separators=(",", ":")), encoding="utf-8")
    elif ckpt_path and is_complete and Path(ckpt_path).is_file():
        Path(ckpt_path).unlink()
    return res


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--T", default="489/20000")
    ap.add_argument("--root", type=int, default=0, choices=(0, 1))
    ap.add_argument("--x-lo", default=None)
    ap.add_argument("--x-hi", default=None)
    ap.add_argument("--time", type=float, default=22.0)
    ap.add_argument("--workers", type=int, default=0)
    ap.add_argument("--out", default=None)
    ap.add_argument("--ckpt", default=None)
    ap.add_argument("--par-ckpt", default=None)
    args = ap.parse_args()
    T = F(args.T)
    rb = list(ROOT_BOXES[args.root])
    if args.x_lo is not None:
        rb[0] = (F(args.x_lo), rb[0][1])
    if args.x_hi is not None:
        rb[0] = (rb[0][0], F(args.x_hi))
    if args.workers != 1 and not args.ckpt:
        res = generate_parallel(
            T, tuple(rb), time_limit=args.time,
            workers=(args.workers if args.workers > 0 else None),
            ckpt_path=args.par_ckpt,
        )
    else:
        res = generate_subtree(T, tuple(rb), time_limit=args.time, ckpt_path=args.ckpt)
    st_txt = "COMPLETA!!!" if res["complete"] else f"PENDIENTE({res['pending']})"
    w_info = f" w={res.get('workers',1)} tasks={res.get('n_tasks',1)}" if "workers" in res else ""
    print(f"T={args.T} root={args.root} x=[{float(rb[0][0]):.5f},{float(rb[0][1]):.5f}]: "
          f"{st_txt} | run={res['dt_run_s']}s tot={res['dt_s']}s{w_info} | nodes={res['nodes']} | leaves={res['leaves']} | max_d={res['max_depth']}")
    print("  stats:", res["stats"])
    if args.out and res["complete"]:
        out_p = Path(args.out)
        out_p.write_text(json.dumps(res, separators=(",", ":")), encoding="utf-8")
        h = hashlib.sha256(out_p.read_bytes()).hexdigest()
        print(f"  SAVED: {out_p} ({out_p.stat().st_size} bytes, sha256={h})")
