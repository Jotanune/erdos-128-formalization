"""Exact coefficient certificate for the proportional-marginal selection lemma.

Run with Python 3.10+ and assertions enabled. Optionally supply the path to
the extracted weighted-halves certificate directory as the sole argument.
This checker has no third-party dependencies and does not import proof files.
Its output certifies the scalar inequalities, subject to the degree bounds
proved by expansion in the accompanying proof. It makes no claim to check the
published equipartition theorems or the graph-to-polynomial arguments.
"""
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
C = Q(16, 27)


def points(n):
    return [Q(i, n) for i in range(n + 1)] if n else [Q(0)]


@lru_cache(None)
def inverse(n):
    """Inverse of evaluation at i/n in the Bernstein basis by exact row reduction."""
    m = n + 1
    a = [[comb(n, j) * x**j * (1 - x)**(n-j) for j in range(m)]
         + [Q(i == j) for j in range(m)] for i, x in enumerate(points(n))]
    for j in range(m):
        k = next(k for k in range(j, m) if a[k][j])
        a[j], a[k] = a[k], a[j]
        a[j] = [v / a[j][j] for v in a[j]]
        for k in range(m):
            if k != j:
                a[k] = [x - a[k][j] * y for x, y in zip(a[k], a[j], strict=True)]
    assert all(r[j] == (i == j) for i, r in enumerate(a) for j in range(m))
    return [r[m:] for r in a]


def positive(order, function):
    """Return all tensor coefficients. The checks use exact Fractions."""
    index = list(product(*(range(n + 1) for n in order)))
    values = {i: function(*(points(n)[x] for x, n in zip(i, order, strict=True)))
              for i in index}
    assert all(isinstance(v, Q) for v in values.values())
    for axis, n in enumerate(order):
        mat = inverse(n)
        values = {i: sum(v * values[i[:axis] + (j,) + i[axis+1:]]
                         for j, v in enumerate(mat[i[axis]]))
                  for i in index}
    assert min(values.values()) > 0
    return values


def medium(k, s):
    """2k times the cost of completing a proportional random third."""
    p = (3 - k) / (2 * k)
    return 2 * k * ((p*p + 2*p*(1-p)/3)*k*s/2 + (1-p)**2*k*k/108)


def hard(t, u, v):
    """(k-a)^2 times the slack from splitting off a maximum-score neighbourhood.

    Put n=k-a and L=k-1. Writing energy in unordered pairs, the first part,
    W-L B/n, costs m-L(2m-D)/n+L²(m-D)/n². The other branch, multiplied by L,
    costs at most (2-L)L²(m-D)/n²+L(L-1)²/8. Hence the degree of the cleared
    slack is at most (7,5,2) in t,u,v. The coefficient of D is nonpositive
    in the cost, so D=s²+(s-a)/3 is the conservative substitution.
    """
    k = (28 + 5*t)/12
    s0 = k/3 - Q(1,24)
    s = s0 + (1 - s0)*u
    a0 = (3*s*s+s)/4
    a = a0 + (1-a0)*v
    D = s*s + (s-a)/3
    L = k-1
    p = (1-a)/(k-a)
    m = k*s/2
    cost = p*D + p*p*(m-D)
    remainder = (2/L-1)*(1-p)**2*(m-D)+(L-1)**2/8
    return (C - 2*(cost+L*remainder))*(k-a)**2


def large(s, amplitude_denominator):
    """Cleared deficit from the centred kernel and the two variance bounds."""
    lam = 2/amplitude_denominator
    V = s*(1-s)**2/(3-2*s)
    return (3-2*s)*amplitude_denominator**2*(C-s-lam**2*(-s**3+(4-3*s)*V))


def compute():
    assert 2*Q(1,8)/Q(3,4)**3 == C
    assert C > Q(9,16)
    assert Q(7,12) < C
    s0 = Q(7,9)-Q(1,24)
    assert (3*s0*s0+s0)/4 > Q(9,16)
    rows = {}
    for j in range(4):
        for label in ('3','4'):
            def small(t):
                k = 1+(j+t)/4
                z = 1/k
                v = 1-z
                m = v/2 if label == '3' else Q(49,256)
                return C-2*((2*z-1)*m+v*v/8)/z**3
            rows[f'{label}_{j}'] = positive((3,), small)
    for j, (a, b) in enumerate(((Q(7,3),Q(11,4)),(Q(11,4),Q(3)))):
        def easy(t):
            k = a+(b-a)*t
            s = (k/3-Q(1,24)) if not j else Q(1)
            return C-medium(k,s)
        rows[f'5_{j}'] = positive((3,), easy)
    rows['6'] = positive((7,5,2), hard)
    assert min(rows['6'].values()) == Q(1072051,50331648)
    mesh = [C,Q(2,3),Q(5,6),Q(1)]
    for j, (a, b) in enumerate(zip(mesh,mesh[1:])):
        def kernel(t):
            s = a+(b-a)*t
            return large(s,max(Q(3),5-3*s))
        rows[f'9_{j}'] = positive((4,), kernel)
    assert sum(map(len,rows.values())) == 199
    return rows


def main():
    if len(sys.argv)>2:
        raise SystemExit("usage: python -B check_selection.py [certificate-directory]")
    rows = compute()
    result = {"coefficients":sum(map(len,rows.values())),
              "minima":{k:str(min(v.values())) for k,v in sorted(rows.items())},
              "comparison":None}
    if len(sys.argv)==2:
        p = Path(sys.argv[1]) / 'CODEX_NATIVE_RESEARCH/density/S147M/proof.json'
        content = p.read_bytes()
        assert sha256(content).hexdigest() == '7e069b80ce3065b7f9e1f478977d1ea98c0c221bcf5ec66b49b393eedbd2a0d1'
        reference = json.loads(content)['bernstein']
        assert sorted(rows)==sorted(reference)
        for key, vals in rows.items():
            items = reference[key]['coefficients']
            other = {tuple(i):Q(c) for i,c in items}
            assert len(vals)==len(items)==len(other)
            for i,c in vals.items():
                assert other[i+(0,)*(3-len(i))]==c
        result["comparison"]="199/199"
    print(json.dumps(result,sort_keys=True,indent=2))


if __name__ == '__main__':
    main()
