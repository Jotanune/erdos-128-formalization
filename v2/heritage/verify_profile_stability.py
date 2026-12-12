"""Independent finite checks for the stability theorem in the Petersen preprint.

Run with Python 3.11 or newer, without -O. These checks complement the separate
compiled-proof records. No certificate, optimiser or graph library is read.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
import json

if not __debug__:
    raise RuntimeError('Assertions required')
P = frozenset(frozenset(ab) for ab in combinations(range(5), 2))
N = {x: P - {y for y in P if x & y} for x in P}
E = {frozenset((x, y)) for x in P for y in N[x]}
assert len(P) == 10 and len(E) == 15
subsets = [frozenset(X) for r in range(11) for X in combinations(P, r)]
independent = [X for X in subsets if all(not e <= X for e in E)]
patterns = [X for X in independent if not any(X < Y for Y in independent)]
stars = [X for X in patterns if len(X) == 4]
assert len(stars) == 5 and set(patterns) == set(stars) | set(N.values())
assert all(set.intersection(*map(set, X)) for X in stars)
minimum = [X for X in subsets if sum(e <= X or e <= P-X for e in E) <= 3]
assert set(minimum) == set(stars + [P-X for X in stars])
assert all(sum(e <= X or e <= P-X for e in E) == 3 for X in minimum)

# Determine the admissible hands without generating them from stars.
menu = {}
for H in subsets:
    if len(H) != 5 or sum(e <= H for e in E) != 2:
        continue
    t = max(len(N[x] & H) for x in H)
    assert t == min(len(N[x] & H) for x in P-H)
    menu[H] = t
assert Counter(menu.values()) == {1: 30, 2: 30}
assert all(any(X < (H if t == 2 else P-H) for X in stars) for H, t in menu.items())
defect = {(H, x): max(0, t-len(N[x] & H)) for H, t in menu.items() for x in P}
assert all(sum(defect[H, x] for x in P) == 5*t-4 for H, t in menu.items())
assert all(sum(defect[H, x] for H, t in menu.items() if t == 1) == 3 for x in P)
columns = [(1, 0), (1, 2), (1, 3), (2, 1), (2, 2), (2, 4)]
bounds = Counter()
edge = []
activations = 0
for X in stars:
    typ = {H: (t, len(X & H)) for H, t in menu.items()}
    mult = Counter(typ.values())
    assert [mult[c] for c in columns] == [6, 12, 12, 12, 12, 6]
    for lam, K, amounts, den in ((Q(0), Q(1, 5), (24, 48, 48, 12, 12, 6), 150),
                                 (Q(1, 4), Q(29, 80), (20, 7, 4, 0, 0, 9), 40)):
        prob = {H: Q(amounts[columns.index(c)], den*mult[c]) for H, c in typ.items()}
        assert sum(prob.values()) == 1
        assert min(prob[H] for H in menu if menu[H] == 1) >= Q(1, 200)
        for H, (t, j) in typ.items():
            obj = (64 if t == 1 else 16) if not lam else (
                ({0: 200, 2: 35, 3: 20}[j]) if t == 1 else (90 if j == 4 else 0))
            assert 2400*prob[H] == obj
        assert all(sum(prob[H]*defect[H, x] for H in menu) + lam*(x not in X) == K for x in P)
        edge.extend(sum(p for H, p in prob.items() if e <= H) - lam*(e <= P-X) for e in E)
        for C in (X, P-X):
            for J in patterns:
                centre = next((x for x in P if N[x] == J), None)
                normal = centre is not None and (not lam or centre in C)
                if normal:
                    use = {H for H in menu if centre in H}
                else:
                    # At q_j=2/5 on the taxed coordinates, 1 otherwise,
                    # select the strict positive branch of each hinge.
                    q = {x: (Q(2, 5) if lam and x in C else Q(1)) for x in J}
                    use = {H for H, t in menu.items() if sum(q[x] for x in H & J) < t}
                activations += len(use)
                constant = sum(prob[H]*menu[H] for H in use)
                slack = Q(1, 12) if normal else 0
                slope = {x: sum(prob[H] for H in use if x in H)-lam*(x in C)-slack for x in J}
                # Affine minimisation over all coordinates of the active cube.
                low = min(constant-sum(slope[x] for x in A) for A in subsets if A <= J)
                margin = low-K-(Q(1, 4) if normal else Q(1, 25))
                assert margin >= 0 and (2400*margin).denominator == 1
                bounds[('neighbour' if normal else 'general', str(margin))] += 1
assert min(edge) == Q(1, 12)
assert sum(bounds.values()) == 300
# With R=A+s the formal quadratic remainder is bounded above by
# 9R²/8+11RD. These are the two gaps after inserting R <= Rmax.
Rmax = Q(203, 2_000_000)
margins = [Q(3, 10_000)-Q(9, 8)*Rmax-Q(1, 6000),
           Q(1, 12)-Q(3, 200)-11*Rmax-Q(1, 15)]
assert all(x > 0 for x in margins)
assert Q(1, 15) > Q(2, 6000)
print(json.dumps(dict(subsets=len(subsets), maximal_independent=len(patterns),
    oriented_minima=len(minimum), admissible_halves=len(menu), checks=sum(bounds.values()),
    strict_or_normal_activations=activations, least_edge_price=str(min(edge)),
    margins=[[k, m, n] for (k, m), n in sorted(bounds.items())],
    arithmetic_gaps=list(map(str, margins))), indent=2))

