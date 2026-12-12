"""Independent finite tests for the equality family of the cut profile.

Every capacity is an integer multiple of 1/N. An energy-minimizing half
has at most one partially occupied site by concavity in a transfer. Its
last occupancy is an integer in these units. The dynamic program therefore
computes the continuous minimum exactly for each of the listed examples.
No relaxation, floating point or minimization package enters.
"""
import os
for k in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'):
    os.environ[k]='1'
from itertools import product
from fractions import Fraction as Q
import json

if not __debug__:
    raise SystemExit('Run with assertions enabled')

def labels():
    words=list(product((0,1),repeat=3))
    # Word weights over the small side have total 4/10, each first
    # marginal 2/10 and each second marginal 1/10. Compare coefficients
    # pointwise, then integrate them against these moment constraints.
    for w in words:
        k=sum(w)
        j=sum(w[i]*w[t] for i in range(3) for t in range(i))
        assert ((k<=1)!=(3-k<=1))
        assert (k-1)*(3-k)==3*k-3-2*j
        if k>=1:
            assert (k-1)*(3-k)>=0
            assert ((k-1)*(3-k)==0)==(k in (1,3))
    assert 3*(3*Q(2,10))-3*Q(4,10)-2*(3*Q(1,10))==0
    kept=[(1,1,1),(1,0,0),(0,1,0),(0,0,1)]
    for w in kept:
        assert bool(w[0] and w[1])==(w==kept[0])
        assert all(w[k]==(w==kept[0])+(w==kept[k+1]) for k in range(3))
    names=[{0,1+i}for i in range(4)]
    for j in range(3):
        names.extend(({2,3,4}-{2+j},{1,2+j}))
    assert {tuple(sorted(n)) for n in names}=={(i,j)for i in range(5)for j in range(i+1,5)}
    graph=set()
    for i,w in enumerate(kept):
        for j in range(3): graph.add((i,4+2*j+(1-w[j])))
    for j in range(3):graph.add((4+2*j,5+2*j))
    assert len(graph)==15
    for i,j in product(range(10),repeat=2):
        assert ((min(i,j),max(i,j)) in graph)==names[i].isdisjoint(names[j])

labels()
def test(n,b):
    # Four core sites, each of capacity u, and six wings of n sites of
    # capacity two. Within each of the three pairs, the offset belongs
    # to the cyclic interval [0,b).
    assert 0<b<=n
    u=3*n-b
    N=4*(6*n-b)
    target=N//2
    r=Q(4*u,N)
    t=Q(1,2)-r
    J=(1-r)*t/2
    T=r*t/2
    assert 4*u+12*n==N and 6*t*Q(n,b)==1-r
    assert 4*(J+T)**2 == J-T
    assert (1+8*(J+T))**2 == 1+32*J
    assert 4*T-J+Q(20,7)*(r-Q(2,5))**2==Q(1,20)-Q(5,7)*(Q(3,100)-J)

    def cost(x,y):
        return sum(x[i]*y[(i+a)%n] for i in range(n) for a in range(b))

    sentinel=N*N+1
    # For fixed wing masses, keep the exact least edge cost within a pair.
    pair={}
    whole=[]
    for z in product(range(3),repeat=2*n):
        x,y=z[:n],z[n:]
        a,d=sum(x),sum(y)
        c=cost(x,y)
        pair[a,d]=min(c,pair.get((a,d),sentinel))
        if 1 not in z:
            equity=c+cost(tuple(2-i for i in x),tuple(2-j for j in y))
            whole.append((a,d,c,equity))
    assert len(whole)==4**n and len(pair)==(2*n+1)**2

    def shore(i,x):
        a=x[0]+x[1+i]
        return a,sum(x)-a

    cut=sentinel
    alpha=0
    for x in product((0,u),repeat=4):
        width=sum(x)
        charge=0
        for i in range(3):
            a,d=shore(i,x)
            # If one side of the core is occupied, no adjacent site can
            # join an independent set there.
            width+=max(j+k for j,k,h,_ in whole if h+a*j+d*k==0)
            charge+=min(h+a*j+d*k+(2*u-a)*(2*n-j)+(2*u-d)*(2*n-k)
                        for j,k,_,h in whole)
        cut=min(cut,charge)
        alpha=max(alpha,width)
    assert Q(alpha,N)==r and Q(cut,N*N)==J

    tables={}
    for a,d in product(range(2*u+1),repeat=2):
        fields=[sentinel]*(4*n+1)
        for (i,j),k in pair.items():
            fields[i+j]=min(fields[i+j],k+a*i+d*j)
        tables[a,d]=fields
    beta=sentinel
    trials=0
    for x in product(range(u+1),repeat=4):
        amount=target-sum(x)
        if not 0<=amount<=12*n:
            continue
        trials+=1
        p,q,z=(tables[shore(i,x)] for i in range(3))
        cost_here=min(p[i]+q[j]+z[amount-i-j]
            for i in range(max(0,amount-8*n),min(4*n,amount)+1)
            for j in range(max(0,amount-i-4*n),min(4*n,amount-i)+1))
        beta=min(beta,cost_here)
    assert Q(beta,N*N)==T
    return dict(order=4+6*n,offsets=b,capacity_denominator=N,
        core_capacity=u,wing_capacity=2,core_patterns=trials,
        alpha=str(r),cut=str(J),minimum=str(T),cut_numerator=cut,
        minimum_numerator=beta)

examples=[test(n,b) for n,b in ((1,1),(2,1),(3,2),(4,3))]
assert examples[0]['alpha']=='2/5' and examples[0]['minimum']=='1/50'
# The two equally weighted endpoints of a single edge have cut zero
# and admit an independent physical half. They realize the endpoint.
examples.append(dict(order=2,alpha='1/2',cut='0',minimum='0'))
print(json.dumps(examples,indent=2))

