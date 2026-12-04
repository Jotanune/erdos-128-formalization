"""Rebuild the B2 rational inequalities directly from the certificate data."""

from fractions import Fraction as Q
from hashlib import sha256
import json
from math import comb
from pathlib import Path
import sys
from time import perf_counter


HERE = Path(__file__).resolve().parent


class Interval:
    def __init__(self, left, right=None):
        self.left = Q(left)
        self.right = self.left if right is None else Q(right)
        assert self.left <= self.right

    @staticmethod
    def of(value):
        return value if isinstance(value, Interval) else Interval(value)

    def __add__(self, other):
        other = self.of(other)
        return Interval(self.left + other.left, self.right + other.right)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.right, -self.left)

    def __sub__(self, other):
        return self + -self.of(other)

    def __rsub__(self, other):
        return self.of(other) + -self

    def __mul__(self, other):
        other = self.of(other)
        corners = (self.left * other.left, self.left * other.right,
                   self.right * other.left, self.right * other.right)
        return Interval(min(corners), max(corners))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.of(other)
        assert other.left > 0
        return self * Interval(1 / other.right, 1 / other.left)

    def __rtruediv__(self, other):
        return self.of(other) / self

    def positive(self):
        return Interval(max(0, self.left), max(0, self.right))

    def square(self):
        values = [self.left**2, self.right**2]
        return Interval(0 if self.left <= 0 <= self.right else min(values), max(values))


def maximum(c0, c1, c2, left, right):
    if c2 < 0 and 2 * c2 * right <= -c1 <= 2 * c2 * left:
        return c0 - c1**2 / (4 * c2)
    return max(c0 + u * (c1 + u * c2) for u in (left, right))


def conversion(T, a, gamma):
    # The cubic-branch value and derivative at the selected contact.
    numerator = 2*T*(1+a) - a**3/6
    tangent = ((2*T-a*a/2)*(1-a) + numerator)/(1-a)**2
    linear = tangent - 2*gamma*a
    constant = numerator/(1-a) - a*linear - gamma*a*a
    for u in (0, Q(1, 3)):
        assert tangent - a/3 - gamma + (gamma-Q(1, 6))*u >= 0
    last = Q(8, 3)*T-Q(1, 72)
    branches = [(Q(1, 3), Q(1, 2),
                 (2*T-constant, 2*T+constant-linear, linear-gamma-Q(1, 24), gamma-Q(1, 24))),
                (Q(1, 2), Q(1),
                 (last-constant, 2*last-linear, last-gamma))]
    for begin, end, coeff in branches:
        degree = len(coeff)-1
        width = (end-begin)/16
        for index in range(16):
            left = begin + index*width
            new = [sum(coeff[t]*comb(t,n)*left**(t-n)*width**n
                       for t in range(n, degree+1)) for n in range(degree+1)]
            for index_b in range(degree+1):
                assert sum(new[n]*Q(comb(index_b,n),comb(degree,n))
                           for n in range(index_b+1)) >= 0
    return constant, linear


def graph_ranges(T, box):
    x, zeta, internal, L = (Interval(*pair) for pair in box)
    y = 1-x
    assert Q(3, 8) < x.left <= x.right < Q(1, 2)
    assert 0 < zeta.left <= zeta.right < 1
    assert Q(1, 25) < internal.left <= internal.right == Q(2, 47)
    assert 0 <= L.left <= L.right <= 1
    alpha = next(A for n in range(3334, 3751) if
                 Q(3, 2)*(A := Q(n, 10000))**2 - Q(5, 4)*A + Q(9, 32) < T)
    h = x/y
    p = Q(1, 2)/y
    q = 1-p
    k = 4*T
    psi = x*(Q(1, 2)-x)/2
    assert psi.right < T
    j0 = k*y.square()
    j1 = Q(2, 47)+psi-T
    assert j0.right < j1.left
    j = j0 + zeta*(j1-j0)
    mu = j/y.square()
    r = 2*mu
    s = (j-T)/(y.square()*q)
    sig = s-r
    t = (T-internal+j)/(y.square()*q)
    C = (h*L+(j-T)/y.square()-t)/p
    H = s-2*k*p
    M = alpha/(2*y)
    P = internal+x*y*L
    R = max(1-alpha/y.left, r.left/(2*s.right))
    assert P.right < Q(3197, 20000) and q.right < R
    assert q.right < r.left and r.right <= M.right and sig.left > 0
    kap = q.right/R
    f = 1-kap
    factor = 1-max(0,H.right)/(4*(r.left-q.right))
    assert factor > 0
    n = (r*sig).right/(factor*4*(r.left-q.right))
    Jtop = (mu-r*t/h+max(0,C.right)*n/h).right
    return locals()


def support(price, curvature, slope, eta, r, m0, top):
    breaks = {-Q(1), top}
    for value in (0, -2*m0/r.right):
        if -1 < value < top:
            breaks.add(value)
    limits = sorted(breaks)
    values = []
    for start, end in zip(limits, limits[1:]):
        midpoint = (start+end)/2
        rate = r.right if midpoint < 0 else r.left
        active = rate*midpoint+2*m0 > 0
        b = (-price if midpoint < 0 else price) - slope - active*eta*rate
        values.append(maximum(-active*eta*2*m0, b, -curvature, start, end))
    return max(values)


def debt(data, entry, endpoint):
    x, y, L, r, dmax, P, Jtop, s, sig, f, i, j = (
        data[key] for key in ("x", "y", "L", "r", "M", "P", "Jtop", "s", "sig", "f", "internal", "j"))
    gamma, a, slope, eta, v, m0, m1 = (Q(entry[key]) for key in
                                        ("gamma", "a", "kappa", "eta", "v", "m0", "m1"))
    assert 0 <= gamma <= Q(1, 8) and v > 0 and 0 < a < Q(1, 3)
    assert eta >= 0 and r.left > 6*Jtop
    assert 2*m1 < dmax.right
    A, b = conversion(data["T"], a, gamma)
    lam = 1-8*gamma
    residual = sig.right - 2*f*m0
    top = min(1, max(residual/s.left, residual/s.right))
    mean = 2*L-1
    assert -1 < top and mean.left <= top
    price = (P-b).positive()
    peak = support((price*y).right, (gamma*y.square()).left, slope, eta, r, m0, top)
    xy = x*y
    a_up = max(0, (i-j).right)
    degree_cost = data["alpha"]*x.right/2
    D = r.right*(1-2*endpoint/dmax.right)
    tangent_term = (r.left-2*endpoint-v/2)*v/D
    assert dmax.right >= r.left-v/2
    fixed = peak + slope*mean + (1+lam)*xy*L/2 + lam*y*P*mean - A
    fixed += min(0, 2*a_up-degree_cost)*endpoint/r.left - xy*tangent_term
    j_factor = (1+lam)*y.square().right + (degree_cost+lam*a_up)/r.left + 4*xy.right*v/D
    b_factor = (x*price).right + lam*a_up/2
    h_factor = (gamma*x.square()-lam*x*(y/2-2*P)/2).left
    return fixed.right, (j_factor, b_factor, h_factor, (lam*xy).left, eta)


def cover(data, objective, multipliers, fixed, required):
    mu, r, L, q, H, k, s, t, h, C, alpha, y, f, kap, M, sig = (
        data[key] for key in ("mu", "r", "L", "q", "H", "k", "s", "t", "h", "C",
                              "alpha", "y", "f", "kap", "M", "sig"))
    cj, cb, ch, cw, eta = objective
    degree_mean, price_mean, m1, m2, m3, m2plus, m5 = multipliers
    assert min(multipliers[2:]) >= 0
    # Cover the two sign branches of W separately, retaining their common boundary.
    def bound(left, right):
        d = Interval(left, right)
        n = (q-d).positive()
        tail = n*(C-k*n)
        shift = d-r
        ratio = d/r
        floors = (d/h).left
        caps = min(1, ((alpha/y-d)/h).right)
        if left > 0:
            caps = min(caps, (1+(tail/d-t)/h).right)
        bounds = []
        for lower, upper, sign in ((0, Q(1, 2), -1), (Q(1, 2), 1, 1)):
            start, end = max(lower, floors), min(upper, caps)
            if start > end:
                continue
            low = (sign < 0)
            independent_energy = mu-(0 if low else d)
            r1 = r*sig+H*n-k*n.square()-shift.square()
            r2plus = (s if low else 0)-mu-f*independent_energy
            r5_zero = -(t if low else 0)+kap*independent_energy
            constant = (cj*mu-(sign*cb+ch)*ratio+eta*shift.positive()
                        + degree_mean*shift-price_mean*L+m1*r1+m2*independent_energy
                        + m3*(tail-t*d)+m2plus*r2plus+m5*r5_zero)
            linear = ((2*sign*cb+4*ch)*ratio-cj*d-eta*shift+price_mean
                      + m3*h*d+(m5*h if low else 0))
            quadratic = -4*ch*ratio-cw
            bounds.append(maximum(constant.right, linear.right, quadratic.right, start, end))
        return max(bounds) + fixed if bounds else None

    # The partition is uniform initially, with exact subdivision on demand.
    cuts = sorted({M.right*n/64 for n in range(65)} | {q.left, q.right, r.left, r.right})
    stack = [(left, right, 0) for left, right in zip(cuts, cuts[1:])]
    maximum_bound = None
    visited = 0
    while stack:
        left, right, depth = stack.pop()
        visited += 1
        upper = bound(left, right)
        if upper is None:
            continue
        if upper < -required:
            maximum_bound = upper if maximum_bound is None else max(maximum_bound, upper)
            continue
        if depth >= 12:
            raise ValueError(f"Surviving interval {left} .. {right}, with debt {upper}")
        midpoint = (left+right)/2
        stack.extend(((left, midpoint, depth+1),(midpoint, right, depth+1)))
    assert maximum_bound is not None
    return maximum_bound, visited


def main():
    source = HERE / sys.argv[1]
    raw = source.read_bytes()
    cert = json.loads(raw)
    T = Q(cert["T"])
    center = (Q(411,1000), Q(1,2), Q(2,47), Q(237,500))
    eps = Q(1, 10_000_000)
    box = tuple(tuple(map(Q, pair)) for pair in cert["box"])
    assert T == Q(1221, 50000)
    assert box == tuple((c-eps, c+eps if n != 2 else c) for n,c in enumerate(center))
    historic_eps = Q(1, 10000)
    historic_box = [(c-(historic_eps/2 if n == 2 else historic_eps),
                     c+(0 if n == 2 else historic_eps)) for n,c in enumerate(center)]
    assert all(a <= l < u <= b for (a,b),(l,u) in zip(historic_box,box))
    ranges = graph_ranges(T, box)
    endpoints = []
    latest = Q(0)
    start = perf_counter()
    for row in cert["bands"]:
        lower, upper = Q(row["m0"]), Q(row["m1"])
        assert lower == latest < upper
        latest = upper
        for m, coeffs in zip((lower, upper), row["duals"], strict=True):
            fixed, objective = debt(ranges, row, m)
            required = Q(row["margin"])
            assert required == Q(1, 1_000_000)
            result, visited = cover(ranges, objective, tuple(map(Q, coeffs)), fixed, required)
            upper_nanos = -((-result*10**9)//1)
            endpoints.append({"m": str(m), "visited": visited,
                              "negative_debt_upper": str(Q(upper_nanos,10**9))})
    assert latest == Q(1437,200000) > ranges["Jtop"]
    print(json.dumps({
        "sha256": sha256(raw).hexdigest(), "endpoint_count": len(endpoints), "endpoints": endpoints,
        "alpha": str(ranges["alpha"]),
        "Jtop_upper": str(Q(-((-ranges["Jtop"]*10**9)//1),10**9)),
        "historic_box_contains_B2": True, "solver_calls": 0,
        "wall_s_internal": round(perf_counter()-start, 4)
    }, indent=2))


if __name__ == "__main__":
    main()
