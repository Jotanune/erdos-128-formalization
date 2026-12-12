#!/usr/bin/env python3
"""Independent integer reader for the three-colour density certificates.

Python 3.10+ and the standard library suffice. Run without arguments to
check both certificates. The output is a JSON receipt on stdout. No
external table, floating point operation or mathematical solver is used.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from gzip import decompress
from hashlib import sha256
from itertools import combinations, permutations
from math import factorial
from pathlib import Path
import json
import sys

DIGESTS = {
    "607": "337338912dd1cad85782b39cdf47e2a108216b6c9d1a417b2a26b26da2eea3b5",
    "4859": "69798ebd6f99016a9bea3df3ee62c8cd5341e4e6268847150650eb3b78ccd973",
}
CLAIMS = {"607": Fraction(607, 2500), "4859": Fraction(4859, 20000)}
GUARDS = {"607": Fraction(607, 2500), "4859": Fraction(2433, 10000)}
HALF = Fraction(1, 2)
UNIT = 10**24
COLOURS = tuple(permutations(range(3)))
EMPTY = ((), ())


def require(test, problem):
    if not test:
        raise ValueError(problem)


def unique(kv):
    out = dict(kv)
    require(len(out) == len(kv), "repeated JSON key")
    return out


def nn(x):
    return type(x) is int and x >= 0


def dot(a, b):
    return sum(i * j for i, j in zip(a, b, strict=True))


def encoding(c, d, indices, roots=0):
    """Colour digits, incidence to ordered roots, internal bits."""
    v = 0
    for i in indices:
        v = 3*v + c[i]
    for i in indices:
        for j in range(roots):
            v = 2*v + d[i][j]
    for i, j in combinations(indices, 2):
        v = 2*v + d[i][j]
    return v


def symmetric_code(c, d, q, first, k):
    return min(encoding(c, d, order, q)
               for order in permutations(range(first, first+k)))


def images(c, d):
    """All position and colour permutations, including stabilizers."""
    for order in permutations(range(len(c))):
        matrix = tuple(tuple(d[i][j] for j in order) for i in order)
        for colours in COLOURS:
            yield order[0], tuple(colours[c[i]] for i in order), matrix


def extensions(c, d):
    """Add the last vertex with any independent set of legal neighbours."""
    n = len(c)
    for shade in range(3):
        pool = tuple(j for j in range(n) if c[j] != shade)
        for count in range(len(pool)+1):
            for neighbours in combinations(pool, count):
                if any(d[i][j] for i, j in combinations(neighbours, 2)):
                    continue
                new = tuple(int(j in neighbours) for j in range(n))
                yield c+(shade,), tuple(d[i]+(new[i],) for i in range(n))+(new+(0,),)


def generate(n, old):
    """An inductive cover, with independent checks of orbit cardinalities.

    Records have the form (colours, adjacency, number of labelled words).
    Every deletion is accounted for by a labelled word at order n-1.
    """
    seen = bytearray((3**n) << (n*(n-1)//2))
    ans, number = [], 0
    ix = range(n)
    for c, d, multiplicity in old:
        for a, b in extensions(c, d):
            number += multiplicity
            if seen[encoding(a, b, ix)]:
                continue
            orbit = {encoding(u, v, ix) for _, u, v in images(a, b)}
            require(6*factorial(n) % len(orbit) == 0, "orbit size")
            for key in orbit:
                require(seen[key] == 0, "overlapping orbits")
                seen[key] = 1
            ans.append((a, b, len(orbit)))
    require(number == sum(z for _, _, z in ans), "missing extension")
    return ans


class Weights:
    def __init__(self, case):
        payload = Path(__file__).with_name("density"+case+".json.gz").read_bytes()
        require(sha256(payload).hexdigest() == DIGESTS[case], "input SHA-256")
        doc = json.loads(decompress(payload), object_pairs_hook=unique)
        require(set(doc) == {"claim", "guard", "lambda", "lower", "upper",
                              "unit", "trade", "squares", "rows", "select"}, "schema")
        require(doc["unit"] == UNIT and nn(doc["unit"]), "scale")
        require(Fraction(doc["lambda"]) == HALF, "complement weight")
        self.claim = Fraction(doc["claim"])
        self.guard = R = Fraction(doc["guard"])
        self.low = l = Fraction(doc["lower"])
        self.high = h = Fraction(doc["upper"])
        self.rate = g = Fraction(doc["trade"])
        require(self.claim == CLAIMS[case] and R == GUARDS[case], "target")
        require(Fraction(6, 25) <= self.claim <= R, "guard direction")
        require(Fraction(1, 5) <= l <= 1/(25*R-3), "lower mass")
        require(Fraction(1, 3) < h <= Fraction(2, 5), "upper mass")
        require((1-h)/(HALF-h) + (1-h)/h > 25*R, "upper endpoint")
        require(0 < g <= max((HALF-h)/h, 1/(25*R-4)), "exchange amplitude")
        require(all((10**5*x).denominator == 1 for x in (l, h)), "mass grid")
        self.L, self.H = int(10**5*l), int(10**5*h)
        widths = dict(size=1, pairs=1, deg=1, R=1, slope=1, sideG=2,
                      SZG=2, windowG=1, sideV=12, SZV=12, windowV=6, toward=28)
        self.rowcount = 0
        self.cells = {}
        for tag, scheme in (("rows", widths), ("select", dict(E=9, J=9, V=17))):
            require(doc[tag].keys() == scheme.keys(), "tests")
            for name, width in scheme.items():
                table = self.cells[name] = {}
                for key, vec in doc[tag][name].items():
                    require(str(int(key)) == key and int(key) >= 0, "prefix")
                    require(len(vec) == width and all(map(nn, vec)), "row")
                    if tag == "select":
                        require(all(u <= vec[0] for u in vec[1:]), "illegal selector")
                    self.rowcount += 1
                    table[int(key)] = tuple(vec)
        self.grams = {}
        self.factors = 0
        allowed = {"G": (0, 2, 4), "T": (1, 3), "S": (1, 3), "N": (2,)}
        for b in doc["squares"]:
            require(b.keys() == {"mode", "mask", "prefix", "q", "codes", "factors"},
                    "factor schema")
            tag, q, ix, mask = b["mode"], b["q"], b["prefix"], b["mask"]
            require(tag in allowed and nn(q) and q in allowed[tag] and nn(ix), "square")
            require((nn(mask) and mask < 4) if tag == "N" else mask is None, "mask")
            codes, vectors = b["codes"], b["factors"]
            require(len(set(codes)) == len(codes) and all(map(nn, codes)), "flags")
            require(all(len(row) == len(codes) and all(type(x) is int for x in row)
                        for row in vectors), "integer factors")
            self.factors += len(vectors)
            require((tag, q, ix, mask) not in self.grams, "duplicate square")
            columns = dict(zip(codes, zip(*vectors, strict=True), strict=True))
            self.grams[tag, q, ix, mask] = {
                (s, t): dot(x, y) for s, x in columns.items() for t, y in columns.items()}

    def row(self, key, ix):
        return self.cells[key].get(ix)

    def single(self, key, ix):
        return self.cells[key].get(ix, (0,))[0]

    def side(self, a, d):
        return tuple(25*d - 6 + sign*(9*a-3) for sign in (-1, 1))

    def size(self, a):
        return (a*self.low.denominator-self.low.numerator,
                self.high.numerator-a*self.high.denominator)

    def window(self, a, b):
        return (10**5*a - self.L)*(self.H - 10**5*b)

    def exchange(self, c, d, candidate, x, y):
        """Fixed term and signed variable term for buying colours 0 and 1."""
        a = c[candidate] == 0
        e = (c[x] == 0 and c[y] == 1)
        fixed = self.rate.denominator*(25*(1-2*a)*e*d[x][y] - (c[y] == 1))
        trade = 50*self.rate.numerator*e*(c[candidate] == 1)*(d[x][y]-d[candidate][x])
        return fixed, trade

    def evaluate(self, c, d):
        """f_6 or the two endpoint values of f_5. The price weight is 1/2."""
        n = len(c)
        k = [encoding(c, d, range(q)) for q in range(n)]
        def gram(tag, q, span, mask=None):
            matrix = self.grams.get((tag, q, k[q], mask))
            if matrix is None:
                return 0
            x = symmetric_code(c, d, q, q, span)
            y = symmetric_code(c, d, q, q+span, span)
            return matrix.get((x, y), 0)

        # Both terms of the quantile row are linear in its weight and
        # selector numerator. Combine the V terms and all N multipliers.
        v = self.row("V", k[4])
        total, chosen = 0, 0
        if v:
            total = v[0]
            chosen = v[1+sum(d[i][4]*(2**i) for i in range(4))]
        for mask in range(4):
            fac = gram("N", 2, 1, mask)
            total += fac
            if mask & (1 << d[1][4]):
                chosen += fac
        chosen *= c[0] == c[4]
        slope = self.single("slope", k[4])*(2*(d[0][4]+(c[4] == c[0])) - 1)

        if n == 6:
            u, v, edge = c[4] == 0, c[5] == 0, d[4][5]
            a = (self.guard.numerator-edge*self.guard.denominator)*self.single("R", k[4])
            a += (2-5*d[0][5])*self.single("deg", k[5])
            a += (450*u*edge-9*(18*u-2)-60*(3*u-1)*(3*v-1))*self.single("size", k[4])
            first, second = self.exchange(c, d, 3, 4, 5)
            a += (first//self.rate.denominator)*self.single("pairs", k[3])
            if (e := self.row("E", k[3])):
                a += first*e[0] + second*e[1+d[0][3]+2*d[1][3]+4*d[2][3]]
            if (side := self.row("sideG", k[4])):
                a += dot(side, self.side(u, edge))
            if (size := self.row("SZG", k[5])):
                a += dot(size, self.size(v))
            a += self.single("windowG", k[4])*self.window(u, v)
            a += slope*(5*d[0][5]+2)
            a += total*((25*edge-10)*(1-2*d[0][4])-2)
            a += chosen*(100*d[0][5]*edge-50*edge+20)
            a += sum(gram("G", q, (6-q)//2) for q in (0, 2, 4))
            return a

        endings = {}
        for t, block in ((1, "T"), (0, "S")):
            b = t*(2*total*(10-20*d[0][4])-40*chosen-4*slope)
            b += gram(block, 1, 2) + gram(block, 3, 1)
            for tag, code, tests in (
                ("SZV", k[4], [x for i in range(3) for x in self.size(c[4] == i)]),
                ("sideV", k[3], [x for i in range(3) for x in self.side(c[3] == i, d[3][4])]),
                ("windowV", k[3], [self.window(c[3] == i, c[4] == i) for i in range(3)])):
                if (line := self.row(tag, code)):
                    w = len(tests)
                    b += dot(line[(1-t)*w:(2-t)*w], tests)
            if (line := self.row("toward", k[2])):
                part = line[14*(1-t):14*(2-t)]
                fixed, trade = self.exchange(c, d, 2, 3, 4)
                p = 2*d[0][2]+d[1][2]
                for i, mask in enumerate((1, 2, 4, 8, 3, 5, 6)):
                    b += fixed*(part[2*i]+part[2*i+1])
                    if mask & (1 << p):
                        b += trade*(part[2*i+1]-part[2*i])
            if (j := self.row("J", encoding(c, d, (1, 2)))):
                fixed, trade = self.exchange(c, d, 0, 3, 4)
                b += fixed*j[0] + trade*j[1+4*(1-t)+d[1][0]+2*d[2][0]]
            endings[t] = b
        return endings[0], endings[1]


def verify(case):
    check = Weights(case)
    levels = {}
    graphs = [EMPTY+(1,)]
    for n in range(1, 7):
        graphs = generate(n, graphs)
        levels[n] = {"orbits": len(graphs), "labelled": sum(m for _, _, m in graphs)}
        if n == 5:
            require(levels[5] == {"orbits": 71, "labelled": 24273}, "order five")
            bound5 = {}
            for c, d, m in graphs:
                unmarked, slopes, keys = 0, [0]*5, set()
                for root, x, y in images(c, d):
                    keys.add(encoding(x, y, range(5)))
                    at0, at1 = check.evaluate(x, y)
                    unmarked += at0
                    slopes[root] += at1 - at0
                require(len(keys) == m, "rooted cover")
                bound5.update(dict.fromkeys(keys, unmarked+sum(max(0, z) for z in slopes)))
            require(len(bound5) == 24273, "deletion table")
    require(len(graphs) == 307, "order six")
    witness = []
    for c, d, count in graphs:
        edges = sum(sum(row) for row in d)//2
        deletions = sum(bound5[encoding(c, d, sub)] for sub in combinations(range(6), 5))
        seen, score = set(), 0
        for _, u, v in images(c, d):
            key = encoding(u, v, range(6))
            if key not in seen:
                score += check.evaluate(u, v)
                seen.add(key)
        require(len(seen) == count, "orbit multiplicity")
        score *= (6*factorial(6))//count
        residual = Fraction(edges, 15) - Fraction(score + deletions, UNIT)
        require(residual > check.claim, "non-strict inequality")
        witness.append((encoding(c, d, range(6)), str(residual)))
    least = min(Fraction(x) for _, x in witness)
    return dict(sha256=DIGESTS[case], case=case, guard=str(check.guard), claim=str(check.claim),
                levels=levels, table_entries=check.rowcount, square_blocks=len(check.grams),
                integer_factors=check.factors, minimum=str(least), margin=str(least-check.claim),
                residuals=witness)


if __name__ == "__main__":
    print(json.dumps([verify(k) for k in (sys.argv[1:] or tuple(DIGESTS))],
                     ensure_ascii=False, indent=2))

