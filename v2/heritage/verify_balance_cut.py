"""Independent exact check of the order-seven cut and degree averages.

Run with Python 3.11+ and --formal path/to/formal. The only inputs are
integer matrices, the chart book and signed target values. All terms
are derived from unordered pairs of free positions, with two marks
and one distinguished omitted position for each degree test.
"""
import os
for v in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'): os.environ[v]='1'
from pathlib import Path
from itertools import permutations,combinations,product
from fractions import Fraction as Q
import hashlib,sys,re,json,math,argparse
if not __debug__:raise SystemExit('Assertions required')
opt=argparse.ArgumentParser(description=__doc__)
opt.add_argument('--formal',type=Path,default=Path(__file__).resolve().parents[1]/'formal')
root=opt.parse_args().formal.resolve()
S=root/'src'
inputs={}

def load(f):
    b=(S/f).read_bytes()
    inputs[f]=hashlib.sha256(b).hexdigest()
    return b.decode('utf-8-sig')

def models():
    h=load('HostData/Plain7.lean')
    codes=int(re.search(r'def book7 : Book := ⟨107,(0x[0-9a-fA-F]+)',h)[1],16)
    for x in range(107):
        a=[[codes>>(72*x+8*i+j)&1 for j in range(7)]for i in range(7)]
        assert all(not a[i][i] for i in range(7)) and all(a[i][j]==a[j][i]for i,j in combinations(range(7),2))
        assert not any(a[i][j]*a[j][k]*a[i][k]for i,j,k in combinations(range(7),3))
        yield a

def subtotal(a,stores):
    # The four non-root positions carry a label in {0,1,2,3}.
    # For a fixed unordered pair bearing the edge test, sum the
    # two orders of this pair and of the opposite pair explicitly.
    value=0
    for i,j in combinations(stores,2):
        k,l=(x for x in stores if x!=i and x!=j)
        m,n,s,t=(stores[x]for x in (i,j,k,l))
        value-=4*(s==t==0)
        if not a[i][j]:continue
        if m==n==0:
            # 8 * dot(delta(s),delta(t)), delta_i(x)=1-3[i=x].
            value+=8*(3-3*(s!=0)-3*(t!=0)+9*(s==t!=0))
        elif m*n==0:
            q=m+n
            value+=12*((1-3*(s==q))*(t==0)+(1-3*(t==q))*(s==0))
    return value

def tags(a,u,v,w,kind):
    # Assign in reverse priority, so that a later assignment wins.
    priority=[(u,1)] if kind==1 else [(v,2),(u,1)] if kind==2 else [(v,2),(w,3),(u,1)]
    rem={z:0 for z in range(len(a)) if z not in (u,v,w)}
    for x,i in priority:
        for z in rem:
            if a[x][z]:rem[z]=i
    return rem

def tests(a):
    s=t=0
    for i,z in permutations(range(7),2):
        f=1-3*a[i][z]
        leaves=[x for x in range(7)if x!=i and x!=z]
        if all(a[i][x]for x in leaves):
            s+=math.factorial(5)*f
        for j in leaves:
            if all(a[i][x]*a[j][x]for x in leaves if x!=j):
                t+=math.factorial(4)*f
    c=[0,0,0]
    for u,v,w in permutations(range(7),3):
        q=a[u][w]+a[v][w]
        if a[u][v]:
            c[1]+=subtotal(a,tags(a,u,v,w,2))
            if q==0:c[2]+=subtotal(a,tags(a,u,v,w,3))
        elif q==0:c[0]+=subtotal(a,tags(a,u,v,w,1))
    return s,t,*c

def total(s,t,x,y,z):
    return 6*5448623422*s+30*550535257*t+6027862*x+4356505257*y+50180470434*z

def read_costs():
    data=load('Balance/Cuts/Data.lean').split('def table : Array ℤ := #[',1)[1].split(']')[0]
    return [int(x)for x in data.split(',')]

def physical(a,w,kind,roots):
    # A separate weighted calculation on the base graph. Repeated
    # roots and positions and a possible zero weight are included.
    n=len(w)
    k,j,t=roots
    m=[]
    for i in range(n):
        if a[k][i]:m.append(1)
        elif kind==3 and a[t][i]:m.append(3)
        elif kind>=2 and a[j][i]:m.append(2)
        else:m.append(0)
    d=[sum(w[x]for x in range(n)if m[x]==i)for i in range(4)]
    assert max(d[1:])<=Q(1,3)
    h=d[0]
    if h:
        pieces=[[w[x]*((m[x]==i)+(m[x]==0)*(Q(1,3)-d[i])/h)for x in range(n)]for i in (1,2,3)]
        assert all(sum(u)==Q(1,3)for u in pieces)
        assert all(sum(u[i]for u in pieces)==w[i]for i in range(n))
        expected=h*h*(36*sum(a[i][j]*u[i]*u[j] for i,j in combinations(range(n),2)for u in pieces)-1)
    else:
        assert d[1:]==[Q(1,3)]*3
        expected=0
    got=0
    for x,y,z,t in product(range(n),repeat=4):
        b=-(m[z]==m[t]==0)
        if a[x][y]:
            for i in (1,2,3):
                g=1-3*(m[z]==i)
                b+=6*((m[x]==i and m[y]==0)or(m[y]==i and m[x]==0))*g*(m[t]==0)
                b+=2*(m[x]==m[y]==0)*g*(1-3*(m[t]==i))
        if b:got+=w[x]*w[y]*w[z]*w[t]*b
    assert got==expected
    return int(not h)


def probes():
    counts=boundary=0
    cases=[
        ([1],[]),
        ([1,1,1,0],[(0,1)]),
        ([1,1,1,0,0,0],[(0,3),(1,4),(2,5)]),
        ([1]*6,[(i,(i+1)%6)for i in range(6)])]
    for v,es in cases:
        a=[[int((i,j)in es or (j,i)in es)for i in range(len(v))]for j in range(len(v))]
        w=[Q(x,sum(v))for x in v]
        for kind in (1,2,3):
            for roots in product(range(len(v)),repeat=3):
                counts+=1
                boundary+=physical(a,w,kind,roots)
    assert boundary
    return {'models':len(cases),'tests':counts,'zero_residual_mass':boundary}

def main():
    trial=probes()
    gram=json.loads(load('data/balance/gram.json'))
    fees=load('Balance/Cuts/Tariffs.lean')
    scale=load('Balance/Receipt.lean')
    costs=read_costs()
    assert len(gram['costs'])==len(costs)==107
    assert gram['scale']==3600000000000000
    assert '6*5448623422 else 0' in fees and '30*550535257 else 0' in fees
    assert '6027862*gated .one s + 4356505257*gated .two s + 50180470434*gated .three s' in fees
    assert '30240000000*Gram.costs j + 3600000000000000*Cuts.costs j < 0' in scale
    assert 4356505257==3*1452168419 and 50180470434==3*16726823478
    assert 30240000000==6*math.factorial(7)*10**6
    row=[]
    for i,a in enumerate(models()):
        t=tests(a)
        y=total(*t)
        assert y==costs[i],(i,t,y,costs[i])
        x=gram['costs'][i]
        numerator=30240000000*x+3600000000000000*y
        d=Q(numerator,30240000000*3600000000000000)
        assert d<0
        row.append(dict(host=i,star=t[0],four_neighbors=t[1],cuts=t[2:],cut_total=y,gram=x,
                        sign_numerator=numerator,total=str(d)))
    ext=max(row,key=lambda r:Q(r['total']))
    print(json.dumps(dict(inputs=inputs,probes=trial,maximum=ext,hosts=row),
           indent=2,ensure_ascii=False,sort_keys=True))
if __name__=='__main__':main()

