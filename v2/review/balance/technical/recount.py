"""Recount the five marked inequalities by unordered pairs and stabilizers.

python -I -S -B recount.py <formal>
If the historical five-column extract is present, also report its agreement.
No data from that extract are used to generate or validate any Lean input.
"""
from pathlib import Path
from itertools import permutations, combinations
from fractions import Fraction as Q
import hashlib, json, re, sys, math

if not __debug__: raise RuntimeError('Assertions required')
src=Path(sys.argv[1])/'src'
sha={}
def read(file):
    b=(src/file).read_bytes()
    sha[file]=hashlib.sha256(b).hexdigest()
    return b.decode('utf-8-sig')

K=(5448623422,550535257,6027862,1452168419,16726823478)
C=tuple(k*q for k,q in zip(K,(6,6,1,3,3),strict=True))
V=frozenset(range(7))
def charges(N):
    degree=0
    pair=0
    alloc=[0,0,0]
    empty=[0,0,0]
    # The five leaves have 5! orders. The four remaining leaves of
    # the complete bipartite graph have 4! orders and five partner slots.
    for a,t in permutations(V,2):
        rem=V-{a,t}
        sign=1-3*(t in N[a])
        if rem<=N[a]:degree+=math.factorial(5)*sign
        for b in rem:
            if rem-{b}<=N[a]&N[b]: pair+=5*math.factorial(4)*sign

    # An unordered pair of test sites and its complementary pair
    # have four orientation choices among the 24 orders.
    for a,b,c in permutations(V,3):
        kinds=[]
        if b in N[a]:
            kinds.append((1,(N[a],N[b],set())))
            if c not in N[a]|N[b]:
                kinds.append((2,(N[a],N[b]-N[c],N[c]-N[a])))
        elif c not in N[a]|N[b]:
            kinds.append((0,(N[a],set(),set())))
        rem=V-{a,b,c}
        for k,parts in kinds:
            assert all(not A&B for A,B in combinations(parts,2))
            H=rem-set.union(set(),*parts)
            for x,y in combinations(rem,2):
                z,t=rem-{x,y}
                empty[k]+=4*(z in H and t in H)
                if y not in N[x]:continue
                for A in parts:
                    r=1-3*(z in A)
                    s=1-3*(t in A)
                    if x in H and y in H:alloc[k]+=8*r*s
                    if (x in A and y in H) or (y in A and x in H):
                        alloc[k]+=12*((t in H)*r+(z in H)*s)
    return [degree,pair]+[s-v for s,v in zip(alloc,empty,strict=True)],empty

a=int(re.search(r'def book7 : Book := ⟨107,0x([0-9a-fA-F]+)',read('HostData/Plain7.lean'))[1],16)
raw=read('Balance/Cuts/Data.lean').split('#[',1)[1].split(']',1)[0]
values=[int(x)for x in raw.split(',')]
assert len(values)==107
rows=[]
for j,v in enumerate(values):
    N=[{y for y in V if a>>(72*j+8*x+y)&1} for x in V]
    for i,adj in enumerate(N):
        assert i not in adj
        assert all(i in N[b] and not adj&N[b] for b in adj)
    row,r=charges(N)
    rows.append([row,r])
    assert sum(c*w for c,w in zip(C,row,strict=True))==v,j
cols=list(zip(*(x for x,_ in rows)))
active=[sum(q!=0 for q in x)for x in cols]
assert all(active) and all(q%5==0 for q in cols[1])
check={'hosts':len(rows),'nonzero_by_column':active,'smallest':min(values),'largest':max(values),
       'omitted_partner_factor_detected_on':active[1],'theorem_scale':30240*10**6,'sha256':sha}
# Historical comparison only. The proof uses the exact rational 1/18.
if (src/'data/balance/inputs.json').exists():
    ref=json.loads(read('data/balance/inputs.json'))
    assert ref['multipliers']==list(K)
    assert ref['selected']==[[21,14],[21,71],[21,112],[20,3],[20,4]]
    maxerr=[Q(0)]*5
    for (row,r),target in zip(rows,ref['baseline'],strict=True):
        assert len(target)==5
        for k in range(5):
            q=Q(row[k])
            if k>=2:q+=r[k-2]*(1-18*Q('0.0553555555'))
            q/=5040*(1,1,6,2,2)[k]
            maxerr[k]=max(maxerr[k],abs(q-Q(target[k])))
    assert max(maxerr)==Q(19,210000000000000000),maxerr
    check['historical_column_max_abs_errors']=list(map(str,maxerr))
print(json.dumps(check,sort_keys=True,indent=2))

