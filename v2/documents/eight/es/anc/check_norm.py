"""Column-norm calculation on the connected triangle-free catalogue."""
from pathlib import Path
from math import factorial
from itertools import permutations, product, chain
from collections import defaultdict
import runpy
reader=runpy.run_path(str(Path(__file__).with_name('check_eight.py')))
def orbit_bound(A):
    n=len(A)
    buckets=defaultdict(list)
    for i,r in enumerate(A):
        buckets[sum(r)].append(i)
    order=tuple(chain(*buckets.values()))
    edges=[(order.index(i),order.index(j))for i in range(n)for j in range(i) if A[i][j]]
    aut=0
    for blocks in product(*(permutations(t)for t in buckets.values())):
        p=tuple(chain(*blocks))
        # A bijection preserving all edges preserves non-edges as well.
        aut+=all(A[p[i]][p[j]] for i,j in edges)
    v,r=divmod(factorial(8)<<len(edges),factorial(8-n)*aut)
    if r:raise ArithmeticError('orbit size')
    return v
if __name__=='__main__':
    graphs=reader['catalogue']()
    for n,expected in enumerate([107520,645120,10321920,82575360],5):
        cases=[orbit_bound(G)for G in graphs[n]if reader['connected'](G)]
        print(n,len(cases),max(cases))
        if max(cases)!=expected:raise ArithmeticError('maximum')
