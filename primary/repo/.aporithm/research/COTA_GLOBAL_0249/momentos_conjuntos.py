"""Cotas conjuntas continuas de grado y precio en el corte físico original."""
from fractions import Fraction as F
from functools import lru_cache
from verificar_minimo_comun import Box, I, R, psi, sign as previous_sign


@lru_cache(maxsize=None)
def alpha_cap(T):
    """Techo racional de independencia por completación en el mismo original."""
    assert F(3, 128) < T < F(1, 32)
    lo, hi = 3333, 3750
    while hi-lo > 1:
        mid = (lo+hi)//2
        if psi(F(mid, 10000), True) < T:
            hi = mid
        else:
            lo = mid
    assert F(1, 3) <= F(hi, 10000) <= F(3, 8)
    assert psi(F(hi, 10000), True) < T
    return F(hi, 10000)


def parameters(T, x, z, cost, density):
    assert x.hi <= F(3, 8) or x.lo >= F(3, 8)
    y = 1-x
    p = F(1, 2)/y
    q = 1-p
    h = x/y
    small = x.hi <= F(3, 8)
    jlo = 4*T*y**2
    jhi = Box(min(I, I+psi(x.hi, small)-T),
              min(I, I+psi(x.lo, small)-T))
    j = Box(min((1-z.lo)*jlo.lo+z.lo*jhi.lo, (1-z.hi)*jlo.lo+z.hi*jhi.lo),
            max((1-z.lo)*jlo.hi+z.lo*jhi.hi, (1-z.hi)*jlo.hi+z.hi*jhi.hi))
    mu = j/y**2
    r = 2*mu
    s = (j-T)/(y**2*q)
    sigma = (j*(1-2*q)-T)/(y**2*q)
    t = (T-cost+j)/(y**2*q)
    C = (h*density+(j-T)/y**2-t)/p
    xy = Box(x.lo*(1-x.lo), x.hi*(1-x.hi))
    alpha = alpha_cap(T)
    return dict(x=x, y=y, xy=xy, p=p, q=q, h=h, j=j, mu=mu,
                r=r, s=s, sigma=sigma, t=t, C=C, L=density,
                alpha=alpha, dmax=(alpha/2)/y, i=cost, T=T)


def moment_bound(data, coefficients, observable, cells):
    """Mayorante racional del dual en todo el continuo de sitios de la caja."""
    assert isinstance(cells, int) and cells > 0
    B, K, a, e, N = coefficients
    assert B >= 0 and K >= 0 and N >= 0
    r, q, h = (data[key] for key in ("r", "q", "h"))
    maximum = None
    for index in range(cells):
        dl = data["dmax"].hi*index/cells
        du = data["dmax"].hi*(index+1)/cells
        v = Box(dl-r.hi, du-r.lo)
        w = Box(max(0, q.lo-du), max(0, q.hi-dl))
        H = (data["s"]-8*data["T"]*data["p"])*w-4*data["T"]*w**2
        lower = dl/h.hi
        upper = min(1, (data["alpha"]/data["y"].lo-dl)/h.lo)
        tail = data["C"]*w-4*data["T"]*w**2
        if dl > 0:
            # Con cola negativa, dividir por el extremo mayor del grado.
            quotient = tail.hi/(dl if tail.hi >= 0 else du)
            upper = min(upper, (h.hi-data["t"].lo+quotient)/h.lo)
        if lower > upper:
            continue
        min_square = 0 if v.lo <= 0 <= v.hi else min(v.lo**2, v.hi**2)
        base = (a*v).hi+B*(H.hi-min_square)
        base += N*((-data["t"]*Box(dl, du)).hi+tail.hi)
        for lo, hi, penalty in ((lower, min(F(1, 2), upper), 0),
                                (max(lower, F(1, 2)), upper, K*dl)):
            if lo > hi:
                continue
            W = Box(lo, hi)
            if observable == "J":
                coefficient = e-v+N*h*Box(dl, du)
                term = (coefficient*W).hi-((e-v)*data["L"]).lo
            else:
                assert observable == "B"
                coefficient = e+N*(h*Box(dl, du)).hi
                term = max(du*abs(2*endpoint-1)+coefficient*endpoint for endpoint in (lo, hi))
                term -= (e*data["L"]).lo
            value = base+term-penalty
            maximum = value if maximum is None else max(maximum, value)
    assert maximum is not None
    bound = maximum+B*(r*data["sigma"]).hi+K*data["mu"].hi
    if observable == "J":
        return (r*(F(1, 2)-data["L"])).hi+bound
    return bound/r.lo


def physical_test(data, residual, bias, pieces=48):
    """Aplicar ambos techos al mismo corte por grado y a su mitad física."""
    assert isinstance(pieces, int) and pieces > 0
    if residual < 0 or bias < 0:
        return "momento_negativo"
    J, W = residual, min(1, bias)
    r, mu, s = (data[key] for key in ("r", "mu", "s"))
    x, y, xy = (data[key] for key in ("x", "y", "xy"))
    L, sig = data["L"], data["sigma"]
    if s.lo <= 0 or r.lo <= 6*J:
        return None
    dmax = data["dmax"].hi
    if dmax <= 2*J:
        return None
    M = min(1, max(0, 1-2*L.lo+2*max(0, sig.hi)/s.lo))
    P = min(R/2, data["i"].hi+xy.hi*L.hi)
    minimum_cost = max(data["i"].lo, data["T"]+data["j"].lo-psi(x.lo, x.hi <= F(3, 8)))
    if minimum_cost > data["i"].hi:
        return "coste_incompatible"
    price = max(0, P-4*data["T"])
    a_upper = max(0, data["i"].hi-data["j"].lo)
    for index in range(pieces):
        m0, m1 = J*index/pieces, J*(index+1)/pieces
        purity = 2*(r.lo-2*m1-4*J)**2/(r.hi*(1-2*m0/dmax))
        degree_cost = data["alpha"]*x.hi/2
        bx = degree_cost*J+min(0, 2*a_upper-degree_cost)*m0
        corrected_M = M
        rest = max(1-data["alpha"]/y.lo, r.lo/(2*s.hi))
        if rest > data["q"].hi:
            factor = 1-data["q"].hi/rest
            numerator = sig.hi-2*factor*m0
            mtop = numerator/(s.lo if numerator >= 0 else s.hi)
            if 2*L.lo-1 > mtop:
                continue
            corrected_M = min(M, max(0, 1-2*L.lo+2*max(0, mtop)))
        saving = purity-corrected_M*W
        cost = max(0, bx)/r.lo+y.hi**2*J+min(P-minimum_cost, xy.hi*L.hi)/2
        cost -= xy.lo*max(0, saving)/4+xy.hi*min(0, saving)/4
        skew = min(1, y.hi*corrected_M+x.hi*W, price/(4*data["T"]))
        if cost >= minimum_cost and cost+price*skew-2*data["T"]*skew**2 >= 2*data["T"]:
            return None
    return "momentos_conjuntos"


def certify(T, box, coefficients, cells=512, pieces=48):
    x, z, cost, density = (Box(*bounds) for bounds in box)
    data = parameters(T, x, z, cost, density)
    J = moment_bound(data, coefficients[0], "J", cells)
    B = moment_bound(data, coefficients[1], "B", cells)
    return physical_test(data, J, B, pieces)



def direct_test(data):
    """Retener los cuadrados de la completación antes de recurrir al dual."""
    r, q, h = (data[key] for key in ("r", "q", "h"))
    k = 4*data["T"]
    linear = (data["s"]-2*k*data["p"]).hi
    coefficient = 4*(r-q).lo-linear
    top = (r*data["sigma"]).hi
    quadratic = 4+k
    nlo = max(0, q.lo-r.hi)
    nhi = q.hi
    if data["dmax"].hi >= q.hi:
        nhi = min(nhi, q.hi*max(0, 1-r.lo/data["dmax"].hi))
    if nlo > nhi:
        return "momentos_directos"
    vertex = max(nlo, min(nhi, -coefficient/(2*quadratic)))
    if quadratic*vertex**2+coefficient*vertex > top:
        return "momentos_directos"
    lower, upper = vertex, nhi
    for _ in range(24):
        mid = (lower+upper)/2
        if quadratic*mid**2+coefficient*mid > top:
            upper = mid
        else:
            lower = mid
    C = data["C"].hi
    nstar = max(nlo, min(upper, C/(2*k)))
    numerator = (r*(h/2-data["t"])).hi+C*nstar-k*nstar**2
    J = numerator/(h.lo if numerator >= 0 else h.hi)
    positive = (data["mu"].hi*max(0, (h/2-data["t"]).hi)+max(0, C)*upper)/h.lo
    B = (4*positive+2*J)/r.lo
    return physical_test(data, J, B, 96)
