"""Exact coefficient check for the paper on paths and quadrilaterals.

Only the Python standard library is needed. Edges in a monomial are edges
between positions. Each free position is fresh, even on an atomic space.
No binary idempotence W**2 == W is used. Triangles alone vanish.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations as choose, permutations, product, zip_longest
import json

if not __debug__:
    raise SystemExit("Run without -O")


class Poly(tuple):
    """Polynomial in one variable with rational coefficients, low degree first."""

    def __new__(cls, a):
        if isinstance(a, (int, Q)):
            a = (a,)
        a = list(map(Q, a))
        while a and not a[-1]:
            a.pop()
        return tuple.__new__(cls, a)

    def __add__(p, q):
        return Poly(x+y for x, y in zip_longest(p, Poly(q), fillvalue=0))

    __radd__ = __add__

    def __neg__(p):
        return Poly(-x for x in p)

    def __sub__(p, q):
        return p+(-q)

    def __rsub__(p, q):
        return q+(-p)

    def __mul__(p, q):
        q = Poly(q)
        a = [Q(0)]*(len(p)+len(q))
        for i, x in enumerate(p):
            if x:
                for j, y in enumerate(q):
                    if y:
                        a[i+j] += x*y
        return Poly(a)

    __rmul__ = __mul__

    def __truediv__(p, s):
        return p*Q(1, s)

    def __pow__(p, n):
        assert isinstance(n, int) and n >= 0
        return (p**(n-1))*p if n else Poly(1)

    def __call__(p, x):
        a = Q(0)
        for v in reversed(p):
            a = a*x+v
        return a

    def diff(p):
        return Poly(i*x for i, x in enumerate(p) if i)


t = Poly([0, 1])


def positive(p, lo, hi):
    """Homogenise. Coefficients include both endpoint tests."""
    n = len(p)-1
    assert n >= 0 and lo < hi
    h = Poly(0)
    z = Poly(1)
    for x in reversed(p):
        h = h*(lo+hi*t)+x*z
        z *= 1+t
    assert len(h) == n+1 and min(h) > 0
    assert h[0] == p(lo) and h[-1] == p(hi)
    return n


def determinant(A):
    if not A:
        return Poly(1)
    return sum((-1)**i*x*determinant([v[:i]+v[i+1:] for v in A[1:]])
               for i, x in enumerate(A[0]))


def minors(A):
    for k in range(1, len(A)+1):
        yield determinant([v[:k] for v in A[:k]])


# Templates for the thirteen monomials. Isolated positions have mass one.
base = dict(r='01', x='0102', y='010203', z='011223', u='01122330',
            a='01020304', b='01020314', c='01122334', m='0112233004',
            h='0112233440', w='020304121314', rr='0123', rx='010234')


def as_edges(word):
    assert len(word) % 2 == 0
    return frozenset(tuple(sorted((int(a), int(b))))
                     for a, b in zip(word[::2], word[1::2]))


types = {}
for key, word in base.items():
    for perm in permutations('01234'):
        E = as_edges(''.join(perm[int(i)] for i in word))
        assert types.setdefault(E, key) == key


@lru_cache(None)
def identify(word):
    E = as_edges(word)
    assert 2*len(E) == len(word) and all(i < j for i, j in E)
    if any(set(choose(v, 2)) <= E for v in choose(range(5), 3)):
        return None
    return types[E]


def empty():
    return {k: Poly(0) for k in base}


def insert(out, scale, edges, missing, *forms):
    """Add the expected product of specified linear forms."""
    for terms in product(*forms):
        a = Poly(scale)
        word = edges
        for coef, atom in terms:
            a *= coef
            word += atom
        for bits in product([0, 1], repeat=len(missing)):
            m = identify(word+''.join(e for e, v in zip(missing, bits) if v))
            if m:
                out[m] += a*(-1)**sum(bits)


def independent(g, l, v, k):
    return [(g, i+k) for i in '012']+[(l, i+k+j+k) for i, j in choose('012', 2)] + [
        (v, '0'+k+'1'+k+'2'+k)]


def symmetric(constant, degree, mean, pair, k):
    return [(constant, ''), (degree, '0'+k)] + [
        (mean/2, i+k) for i in '12'] + [(pair/2, '0'+k+i+k) for i in '12']


def alternating(j, k):
    return [(j, '1'+k), (-j, '2'+k), (1, '0313' if k == '3' else '0414'),
            (-1, '0323' if k == '3' else '0424')]


def square(out, scale, form, *coefs):
    edges, missing = ('', ('01', '02', '12')) if form is independent else (
        '12', ('01', '02'))
    insert(out, scale, edges, missing, form(*coefs, '3'), form(*coefs, '4'))


def low():
    v, g = Q(37, 10), Q(4, 25)
    q = v*v+9
    ell = (3+18*g+6*v-v*v)/(2*q)
    i, j = Q(169, 500), -Q(113, 500)
    out = empty()
    out.update(x=Poly(3*(Q(69, 500)-Q(2, 25))), rx=Poly(Q(6, 25)),
               rr=Poly(Q(6, 25)), z=Poly(-Q(297, 100)), u=Poly(3), y=Poly(-Q(3, 100)))
    square(out, -1, independent, g, -1, v)
    square(out, -q, symmetric, 0, -i, i-ell, Q(1))
    square(out, -(q-12)/4, alternating, j)
    assert q > 12 and not any(out[k] for k in ('r', 'm', 'h', 'w', 'u'))
    x, y, z, a, b, c, d, e = (out[k] for k in 'x y z a b c rr rx'.split())
    l = -Q(49, 1000)
    A = [[x, y/2, z/2, 0], [y/2, a, b/2, l], [z/2, b/2, c, e/2-l], [0, l, e/2-l, d]]
    det = list(minors(A))
    assert all(len(p) == 1 and p[0] > floor for p, floor in zip(
        det, (Q(9, 100), Q(13, 1000), Q(14, 1000), Q(5, 10**6))))
    return list(map(str, (p[0] for p in det)))


def band(second):
    A, B, P, S = t*t+3*t+1, t*(t+3)**2, t*(t+2), t+1
    v, N = t+2, t+Q(1, 2)
    g = (2*t+1)/3
    C, H = (v-3)*A+3*g, A/2-g
    q = (v*v+9)*P-4*N
    f = ((3+6*v-v*v)*P*A+18*g*P+2*C-8*N*S)/2
    m = 3*P*B+2*(S*q-f)
    lo = Q(61, 100)
    if second:
        i, j, kb = (3-t)/5, (19-12*t)/20, 2*B/25
        hi = Q(313, 200)
        assert 4*A(hi) < B(hi)
    else:
        i, j, kb = (4-t)/6, (9-6*t)/10, 3*(A-21*B/100)/2
        hi = Q(2)
        assert 50*A(hi) == 11*B(hi)
    assert C == t*P and P == A-S and 5*A(lo) > 2*B(lo)
    assert 5*A-2*B == -(2*t+5)*(t*t+t-1)
    assert S*B-A**2 == t**3+4*t*t+3*t-1
    assert A**2-(B-2*A)*S == t**3+4*t*t+5*t+3
    degrees = [positive(p, lo, hi) for p in (q-12*P, m, H, A*B.diff()-A.diff()*B)]
    assert positive(S*B-A**2, lo, hi) == 3

    # Numerator in the common positive scale P A^4 q B^2.
    out = empty()
    scale = A**3*q*m
    out.update(x=scale*((B-2*A)*S-A*kb), rr=scale*A*kb,
               y=-scale*A*B/100, z=-99*scale*A*B/100, u=scale*A*B)
    square(out, -P*A**2*q*B**2, independent, g, -A, v*A)
    square(out, -A**2, symmetric, A*(f-S*q), -i*q*A*B, (i*q*A-f)*B, q*A*B)
    square(out, -(q-12*P)*A**4*q*B**2/4, alternating, j)
    # Reconstruct the coincidence correction directly on the two roots.
    # (C-2N A+2H)d_i +2N A p_ij -2H d_j multiplies (A p_ij-S d_i)^2.
    insert(out, 2*A*q*B**2, '', ('01',),
           [(C-2*N*A+2*H, '02'), (2*N*A, '0212'), (-2*H, '12')],
           [(A, '0313'), (-S, '03')], [(A, '0414'), (-S, '04')])
    out['a'] -= P**3*q*B**2
    assert all(not out[k] for k in ('m', 'h', 'w', 'u'))

    # Remove rx and the linear moment r, then centre the 3 by 3 form.
    # Multiply all entries by a further A B^3.
    y, z, a, b, c = (out[k]*A*B**3 for k in 'yzabc')
    u = out['a']+out['b']+out['c']
    v00 = A*B*B*(B*out['x']+A*out['rx']+A*(out['y']+out['z']))+2*A**3*B*u
    assert A*B**3*out['rr']+B**4*out['r']+v00 == A**3*B*u
    L = [[v00, y/2, z/2], [y/2, a, b/2], [z/2, b/2, c]]
    assert max(map(len, sum(L, []))) <= 36
    degrees += [positive(p, lo, hi) for p in minors(L)]
    assert degrees == [4, 6, 2, 4, 33, 70, 105]
    return dict(range=[str(lo), str(hi)], degrees=degrees)


def maximum():
    lo, hi = Q(15811580413565, 10**14), Q(15811580413566, 10**14)
    v = Q(142398936, 10**8)
    A, B = t*t+3*t+1, t*(t+3)**2
    p = hi*A*B-(B-2*A)*(t+1)
    assert (hi-lo)*A(v)*B(v) > p(v)
    slope = p.diff()(v)
    H = sum(p[j]*sum((k+1)*v**k*t**(j-2-k) for k in range(j-1)) for j in range(2, 6))
    assert p == p(v)+slope*(t-v)+(t-v)**2*H
    assert H[0] > Q(1, 2) and min(H[1:]) > 0
    assert 2*p(v) > p.diff()(v)**2
    b = 20*t**3-(4-6*t*t)*3*(t-Q(21, 100))/2
    assert positive(b, Q(11, 50), Q(2, 5)) == 3
    assert 20*Q(1, 4)**3 > (4-6*Q(1, 4)**2)*Q(2, 25)
    return dict(lower=str(lo), upper=str(hi), t=str(v))


def graph(n):
    if n == 5:
        return [{(i+1) % n, (i-1) % n} for i in range(n)]
    if n == 16:
        return [{i ^ a for a in (1, 2, 4, 8, 15)} for i in range(n)]
    # Binary polynomial of degree <12 times a fixed generator, plus parity.
    assert n == 100
    generator = sum(1 << i for i in (0, 1, 5, 6, 7, 9, 11))
    words = [0]
    for j in range(12):
        words += [x ^ (generator << j) for x in words]
    ext = [x | ((x.bit_count() & 1) << 23) for x in words]
    masks = {x >> 2 for x in ext if x.bit_count() == 8 and x & 3 == 3}
    assert len(masks) == 77
    M = [0] + [1 << i for i in range(22)] + sorted(masks)
    N = [set() for _ in range(100)]
    for i, j in choose(range(100), 2):
        ok = (j <= 22 if i == 0 else
              j > 22 and M[i] & M[j] if i <= 22 else
              not (M[i] & M[j]))
        if ok:
            N[i].add(j)
            N[j].add(i)
    return N


def equality():
    # Order, degree, common neighbours on nonedges. Trace counts use repeats.
    rows = []
    for n, k, mu, r, F, u in (
        (5, 2, 1, Q(2, 5), Q(1, 10), Q(6, 125)),
        (16, 5, 2, Q(5, 16), Q(3, 20), Q(65, 4096)),
        (100, 22, 6, Q(11, 50), Q(42, 275), Q(407, 125000))):
        neighbors = graph(n)
        assert all(len(s) == k and i not in s for i, s in enumerate(neighbors))
        for i, j in choose(range(n), 2):
            assert (i in neighbors[j]) == (j in neighbors[i])
            assert len(neighbors[i] & neighbors[j]) == (0 if j in neighbors[i] else mu)
        assert r == Q(k, n) and k*(k-1) == (n-k-1)*mu
        assert F == (1-2*r)*Q(mu, k)
        assert u == (r-F)*r*r == Q(k*k+(n-k-1)*mu*mu, n**3)
        rows.append([n, k, mu, str(r), str(F), str(u)])
    for v0, sign in ((Q(3, 2), 1), (Q(6, 5), -1)):
        a = v0**2+3*v0+1
        rho = a/(v0*(v0+3)**2)
        f = (1-2*rho)*(v0+1)/a
        assert sign*((rho-f)*rho**2-rho**2/2+27*rho/256) > 0
    return rows


if __name__ == '__main__':
    print(json.dumps(dict(low=low(), first=band(False), second=band(True),
                          maximum=maximum(), equality=equality()), indent=2))
