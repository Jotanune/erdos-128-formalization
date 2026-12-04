"""A scalar joint density and cut-cost envelope for the remaining core."""
from fractions import Fraction as F
from pathlib import Path
import json
import sys
from time import monotonic

sys.path.insert(0, str(Path(".").resolve().parent))
from nexus_bound.cycles.b08.audit_certificate import (
    ALPHA, EPS, I, LEFT, RIGHT, T, poly_add as add, poly_mul as mul,
    poly_scale as scale, positive_ray_transform as ratio, shifted_at,
)


P0 = F(151, 1000)
P1 = F(3197, 20000)
CONTACTS = tuple(map(F, ("0", "1/400", "1/200", "3/400", "1/100", "3/200", "1/50", "3/100", "1/25")))


def enclosure(a, b, T, penalty, P_end):
    x, y, k = (F(0), F(1)), (F(1), F(-1)), (F(1, 2), F(-1))
    xy, xk, yk, yy = mul(x, y), mul(x, k), mul(y, k), mul(y, y)
    xxk = mul(x, xk)
    max_j = add((I-T,), scale(xk, F(1, 2)))
    parabola, derivative = shifted_at(T, a, F(0))
    eps = F(0) if parabola < 0 < derivative else EPS
    m = add((T,), scale(yk, -eps))
    y_m = mul(y, m)
    bounds = lambda p, v: ratio(p, v, a, b)
    r_hi = bounds(scale(max_j, 2), yy)[1]
    s_hi = bounds(add(max_j, (-T,)), yk)[1]
    mu_lo = bounds(m, xy)[0]
    d_lo = 4 * bounds(add(scale(m, 2), scale(xk, -1)), xy)[0] - max(0, s_hi - 4*T/(1-a))
    change = bounds(x, mul(y, yk))[1]
    gamma = bounds(add(y_m, scale(xk, -ALPHA/2)), mul(x, yy))[0]
    q_lo = (F(1, 2)-b)/(1-b)
    B_lo = T/(1-a)**2

    controls = []
    for P in (P0, P_end):
        cap = I - penalty * (P-P0)
        price = add(add(scale(xk, 2*(P-cap-T)), scale(xy, -2*(T-cap))), scale(y_m, -1))
        price_upper = max(0, bounds(price, xxk)[1])
        level = add(xxk, scale(add(scale(x, T-cap), y_m), -2))
        intercept = bounds(mul(m, level), mul(xy, xxk))[1]
        deriv = bounds(add(level, scale(y_m, -2)), mul(xxk, yy))[1]
        A = mul(x, add((cap,), scale(k, 2*P)))
        need = bounds(add(scale(y, 2*T), scale(A, -1)), scale(mul(yk,k), 2))[0]
        controls.append((price_upper, intercept, deriv, min(gamma, need), need))
    best = None
    c = 4+4*T
    for n0 in CONTACTS:
        s0 = d_lo+2*c*n0
        if s0<=0 or n0*(d_lo+c*n0)<0:
            continue
        if max(d + C * r_hi * change/s0 for C,_,d,_,_ in controls)>=0:
            continue
        # For a fixed x the upper envelope is convex in P.  Its upper
        # endpoint chords lie above the whole interval.  A tangent of the
        # lower convex price function at a fixed F0 yields an affine bound
        # in each of the two lower branches K>=min(gamma, need).
        f_values = [min(v[3] for v in controls), max(v[3] for v in controls)]
        f_values += [sum(f_values)/2, F(0)]
        for f in f_values:
            f = min(s_hi/2,max(F(0),f))
            slope = q_lo+B_lo*s_hi/(s_hi-f)**2
            const = -B_lo*f*f/(s_hi-f)**2
            gaps = [slope*requirement+const-intercept-C*n0
                    for C,intercept,_,requirement,_ in controls]
            gap = min(gaps)
            if best is None or gap>best[0]:
                best = gap, n0, f, gaps
    if best is None:
        return {"state": "slope_open"}
    gap, n0, f, ends = best
    return {"state": "closed" if gap>0 else "open", "gap": str(gap), "n0": str(n0),
            "tangent": str(f), "endpoint_gaps": list(map(str, ends)),
            "endpoint_demands": [str(v[-1]) for v in controls], "mu_lower": str(mu_lo)}


if __name__ == "__main__":
    start = monotonic()
    T = F(sys.argv[1]) if len(sys.argv)>1 else T
    P_end = F(sys.argv[2]) if len(sys.argv)>2 else P1
    count = int(sys.argv[3]) if len(sys.argv)>3 else 8
    assert 1<=count<=16 and P0<P_end<=P1
    candidates = tuple(map(F,("1/5","1/6","3/20","1/7","1/8")))
    results = []
    for penalty in candidates:
        cells = []
        for index in range(count):
            a,b = (LEFT+(RIGHT-LEFT)*F(k,count) for k in (index,index+1))
            cells.append({"x":list(map(str,(a,b))),**enclosure(a,b,T,penalty,P_end)})
        print(penalty,sum(row["state"]=="closed" for row in cells),
              [round(float(F(row.get("gap","-1"))),6) for row in cells])
        results.append({"penalty":str(penalty),"cells":cells})
        if monotonic()-start>6:
            break
    out = {"analytic_channel":"empirical_probe","target":str(T),"P":[str(P0),str(P_end)],
           "count":count,"elapsed_internal_s":monotonic()-start,"results":results}
    Path(f"cycles/b09/joint_budget_{T.numerator}_{T.denominator}_{P_end.numerator}_{P_end.denominator}_{count}.json").write_text(
        json.dumps(out,indent=2)+"\n",encoding="utf-8")
