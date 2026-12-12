"""Independent check of a dissociated exchangeable law on eight positions.

Usage: python -I -S -B eight.py [eight.json]
The report is printed on standard output.  No imports from other checkers.
Only integers and exact fractions are used.  Requires Python 3.10 or later.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from itertools import combinations as choose, permutations as orders, product
from math import gcd, factorial
from pathlib import Path
import json
import sys

if not __debug__ or sys.flags.optimize:
    raise RuntimeError("Run without optimisation")
if len(sys.argv)>2:
    raise SystemExit(__doc__)
file=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name("eight.json")
raw=file.read_bytes()
def unique(pairs):
    d=dict(pairs)
    assert len(d)==len(pairs)
    return d
data=json.loads(raw,object_pairs_hook=unique)
assert set(data)=={"x","F","H","cost"}
x,F,H,cost=(data[k] for k in ("x","F","H","cost"))
assert [len(z) for z in (x,F,H,cost)]==[410,218,91,410]
assert all(type(a) is int for a in x+F+H+cost)
N=sum(x)
D=factorial(8)*N
assert gcd(*x)==1 and (min(x)<<60)>N
def digest(z):
    return sha256(json.dumps(z,separators=(',',':'),sort_keys=True).encode()).hexdigest()
result={"input":sha256(raw).hexdigest(),"N":N,"minimum_probability":str(Q(min(x),N))}
margin=Q(sum(a*b for a,b in zip(x,cost)), N*max(map(abs,cost)))
assert Q(-23,10**8)<margin<Q(-22,10**8)
result["cyclic_relative"]=str(margin)
result["cyclic_expectation"]=str(Q(sum(a*b for a,b in zip(x,cost)), N*3360))

@cache
def pairs(n,co=False):
    if co:
        return tuple((i,j) for j in range(n) for i in range(j))
    return tuple(choose(range(n),2))
def code(g,s,co=False):
    return sum(g[s[i]][s[j]]<<r for r,(i,j) in enumerate(pairs(len(s),co)))
def decode(n,w,co=False):
    assert 0<=w<1<<(n*(n-1)//2)
    a=[[0]*n for _ in range(n)]
    for k,(i,j) in enumerate(pairs(n,co)): a[i][j]=a[j][i]=(w>>k)&1
    return tuple(map(tuple,a))
def tf(g):
    return all(not(g[i][j] and g[i][k] and g[j][k]) for i,j,k in choose(range(len(g)),3))
def canonical(g,k=None):
    """External file convention only. The first k vertices, if specified, are fixed."""
    n=len(g)
    deg=list(map(sum,g))
    cells=defaultdict(list)
    for i in range(k or 0,n):
        sig=(deg[i],tuple(sorted(deg[j] for j in range(n) if g[i][j]))) if k is None else (g[i][:k],deg[i])
        cells[sig].append(i)
    choices=[]
    for _,c in sorted(cells.items()):
        choices.append([tuple(c)] if all(g[i]==g[c[0]] for i in c) else orders(c))
    return min(code(g,tuple(range(k or 0))+sum(a,())) for a in product(*choices))
def catalog():
    """Grow the full list by every independent neighbourhood."""
    fam=[[()]]
    for n in range(1,9):
        labels=set()
        for g in fam[-1]:
            for row in product((0,1),repeat=n-1):
                if any(row[i] and row[j] and g[i][j] for i,j in pairs(n-1)):continue
                h=tuple(r+(z,) for r,z in zip(g,row))+(row+(0,),)
                labels.add(canonical(h))
        fam.append([decode(n,z) for z in sorted(labels)])
    assert list(map(len,fam))==[1,1,2,3,7,14,38,107,410]
    h=digest([code(g,range(8)) for g in fam[-1]])
    assert h=='596eabf5a528b69ec062c482343c38bf14a858b22989c40cb3831e9594d61ec5'
    result["host_order"]=h
    return fam
def components(g):
    avail=set(range(len(g)))
    out=[]
    while avail:
        comp={avail.pop()}
        while (new:={v for v in avail if any(g[u][v] for u in comp)}):
            comp|=new
            avail-=new
        out.append(comp)
    return out
def geometry(fam):
    # Check orbit sizes directly by counting permutations preserving edges.
    dim=[0]*9
    bound=[0]*9
    labelled=[1]+[0]*8
    for n in range(1,9):
        for g in fam[n]:
            es=[(i,j) for i,j in pairs(n) if g[i][j]]
            aut=sum(all(g[p[i]][p[j]] for i,j in es) for p in orders(range(n)))
            assert factorial(n)%aut==0
            labelled[n]+=factorial(n)//aut
            if len(components(g))==1 and n>=2:
                dim[n]+=1
                bound[n]=max(bound[n],(factorial(8)//(aut*factorial(8-n)))<<len(es))
    assert dim==[0,0,1,1,3,6,19,59,267]
    assert sum(dim[5:])==351
    assert max(bound[5:])==bound[8]==82575360
    assert labelled[8]==4682270
    result.update(connected=dim,labelled=labelled,derivative_bounds=bound)

def five():
    """Decode input by its own label convention, then test on every ordered word."""
    a={z:decode(5,z,True) for z in range(1024)}
    a={z:g for z,g in a.items() if tf(g)}
    assert len(a)==388
    f0={z:canonical(g,3) for z,g in a.items()}
    h0={z:canonical(g,2) for z,g in a.items()}
    f=dict(zip(sorted(set(f0.values())),F,strict=True))
    h=dict(zip(sorted(set(h0.values())),H,strict=True))
    fv={z:f[u] for z,u in f0.items()}
    hv={z:h[u] for z,u in h0.items()}
    fo={}
    ho={}
    wrong=0
    for z,g in a.items():
        ff={code(g,a+b,True) for a in orders(range(3)) for b in orders((3,4))}
        hh={code(g,(0,1)+b,True) for b in orders((2,3,4))}
        assert all(fv[q]==fv[z] for q in ff) and all(hv[q]==hv[z] for q in hh)
        row=[]
        inv=[]
        for i in range(1,5):
            tail=tuple(j for j in range(1,5) if i!=j)
            row.append(code(g,(0,i)+tail,True))
            inv.append(code(g,(i,0)+tail,True))
        assert sum(hv[q] for q in row)==0
        wrong+=sum(hv[q] for q in inv)!=0
        fo[min(ff)]=ff
        ho[tuple(sorted(h0[q] for q in row))]=set(h0[q] for q in row)
    assert len(fo)==57 and len(ho)==35 and sum(map(len,ho.values()))==91
    assert set.union(*ho.values())==set(h) and wrong>0
    result.update(centred_rows=len(ho),first_argument_failed=wrong,orbits_of_F=len(fo))
    return fv,hv

def labels(k,root):
    """Orbit basis modulo permutations of one free group. Internal order by min colex code."""
    free=(8-k)//2
    n=k+free
    g=decode(k,root,True)
    by={}
    if k==6:
        masks=[s for s in range(64) if all(not(g[i][j] and s>>i&1 and s>>j&1) for i,j in pairs(6))]
        return {s:i for i,s in enumerate(masks)},masks
    for w in range(root,1<<len(pairs(n)),1<<len(pairs(k))):
        a=decode(n,w,True)
        if tf(a):by[w]=min(code(a,tuple(range(k))+p,True) for p in orders(range(k,n)))
    all_labels=sorted(set(by.values()))
    ids={a:i for i,a in enumerate(all_labels)}
    return {w:ids[z] for w,z in by.items()},all_labels

def blocks(fam):
    gram={}
    alpha={}
    ids={}
    for k in (0,2,4,6):
        for g in fam[k]:
            # Use min colex root word. In particular this need not be the representative stored in the input.
            r=min(code(g,p,True) for p in orders(range(k)))
            assert (k,r) not in gram
            m,a=labels(k,r)
            alpha[k,r]=a
            ids[k,r]=m
            gram[k,r]=[[0]*len(a) for _ in a]
    assert len(gram)==48 and sum(map(len,gram.values()))==1690
    return gram,ids,alpha

def wiring():
    # f(X,Y,Z) = E_{U,V} F(X,Y,Z,U,V), h(X,Y)= E_{A,B,C} H(X,Y,A,B,C).
    # F²: abc.de × abc.fg. H²: ab.cde × ab.fgh. HF: ab.cde × abf.gh.
    return tuple((p[:6],p[7:1:-1],p[:3]+p[5:7],p[:2]+p[5:],p[:4]+p[6:],p[6],p[7])
                 for p in orders(range(8)))

def accumulate(fam,weights):
    fv,hv=five()
    gram,ids,alpha=blocks(fam)
    bases={k:{r:(m,ids[k,r]) for (kk,r),m in gram.items() if kk==k} for k in (0,2,4,6)}
    m0,u0=bases[0][0]
    m2=bases[2]
    m4=bases[4]
    m6=bases[6]
    joint={k:[[0]*(1<<len(pairs(8-k))) for _ in range(1<<len(pairs(k)))] for k in (2,3,4)}
    j2,j3,j4=joint.values()
    plan=wiring()
    assert len(plan)==40320
    labels5=tuple(orders(range(8),5))
    labels6=tuple(orders(range(8),6))
    for index,(g,z) in enumerate(zip(fam[8],weights,strict=True)):
        ck=0
        # The colex encodings contain their initial subgraphs as low-order bits.
        a5={p:code(g,p,True) for p in labels5}
        a6={}
        for p in labels6:
            v=g[p[5]]
            a6[p]=a5[p[:5]]+((v[p[0]]+2*v[p[1]]+4*v[p[2]]+8*v[p[3]]+16*v[p[4]])<<10)
        for left,right,second,mixed,tail,s,t in plan:
            u=a6[left]
            v=a6[right]
            r=u&1
            q=u&63
            a=u&1023
            b=a5[mixed]
            ck+=fv[a]*fv[a5[second]]+3*hv[a]*hv[b]-6*hv[a]*fv[b]
            # Complete disjoint labelled laws, second word in reversed order.
            j2[r][v]+=z
            j3[u&7][v&1023]+=z
            j4[q][v&63]+=z
            # Only permutations with a prescribed ordered root graph are retained.
            m0[u0[q]][u0[v&63]]+=z
            m,i=m2[r]
            m[i[a]][i[b]]+=z
            if q in m4:
                m,i=m4[q]
                m[i[u]][i[a6[tail]]]+=z
            if u in m6:
                m,i=m6[u]
                a=sum(g[s][a]<<d for d,a in enumerate(left))
                b=sum(g[t][a]<<d for d,a in enumerate(left))
                m[i[a]][i[b]]+=z
        assert ck==12*cost[index],(index,ck,cost[index])
    result.update(host_rows=len(weights),permutations=len(plan)*len(weights))
    return joint,gram,alpha

def disjoint(joint):
    q={}
    for k,j in joint.items():
        a=list(map(sum,j))
        b=list(map(sum,zip(*j)))
        assert sum(a)==sum(b)==D
        assert all(D*v==r*c for row,r in zip(j,a) for v,c in zip(row,b))
        if k==2:assert Q(a[1],D)==Q(343,1250)
        if k==3:assert Q(sum(u for i,u in enumerate(a) if i.bit_count()==2),D)==Q(113237133,500000000)
        q[k]=dict(tested=len(a)*len(b),positive=sum(v>0 for row in j for v in row),sha256=digest(j))
    assert sum(z["tested"] for z in q.values())==77824
    assert sum(z["positive"] for z in q.values())==15975
    result.update(joint=q)

def forced(k,r,M,words):
    n=len(M)
    if k==0:
        rowtot=list(map(sum,M))
        assert sum(rowtot)==D
        assert all(D*v==a*b for row,a in zip(M,rowtot) for v,b in zip(row,rowtot))
        return [[D*(i==j)-rowtot[i] for j in range(n)] for i in range(1,n)]
    if k==6:return []
    gs=[decode((8+k)//2,j,True) for j in words]
    if k==4:return [[1250*g[4][5]-343 for g in gs]]
    assert k==2
    triples=((2,3,4),(3,4,2),(4,2,3))
    rows=[]
    for mask in range(3 if r else 4):
        rows.append([sum(1250*g[i][j]-343 for i,j,z in triples if g[0][z]+2*g[1][z]==mask) for g in gs])
    rows.append([500000000*(sum(g[i][j] for i,j,_ in triples)==2)-113237133 for g in gs])
    return rows

def dot(a,b):
    return sum(u*v for u,v in zip(a,b))
def complement(M,rows):
    piv=[]
    echelon=[]
    for z in rows:
        assert all(dot(z,a)==0 for a in M)
        for t,y in zip(piv,echelon):
            if z[t]:
                z=[c*y[t]-d*z[t] for c,d in zip(z,y)]
                d=gcd(*z)
                assert d>0
                z=[c//d for c in z]
        t=max(range(len(z)),key=lambda i:abs(z[i]))
        assert z[t] and t not in piv
        piv.append(t)
        echelon.append(z)
    return [i for i in range(len(M)) if i not in piv]

def check_PD(M,selected):
    """Integer congruence with an exact final dominance test.

    The opportunistic nearest-integer operations select the change of
    basis only. No rounded sign or approximation is trusted.
    """
    s=[[(M[i][j]<<60)-D*(i==j) for j in selected] for i in selected]
    n=len(s)
    B=1<<156
    u=[]
    image=[]
    d=[]
    for i in range(n):
        line=[0]*i+[B]
        for j in range(i):
            p=dot(line,image[j])
            q=(B*p+d[j]//2)//d[j]
            for k,t in enumerate(u[j]):
                line[k]-=(q*t+B//2)//B
        assert len(line)==i+1 and line[-1]==B
        u.append(line)
        # Truncation by zip here means padding the remaining entries by zero.
        image.append([dot(a,line) for a in s])
        d.append(dot(line,image[-1]))
        assert d[-1]>0
    slack=[]
    for i,a in enumerate(u):
        off=sum(abs(dot(a,col)) for j,col in enumerate(image) if j!=i)
        assert off<d[i]
        slack.append(d[i]-off)
    return dict(congruence=digest(u),slack_bits=min(slack).bit_length())

def psd(gram,words):
    rec=[]
    sums=Counter()
    for (k,r),m in sorted(gram.items()):
        assert all(len(a)==len(m) and list(b)==a for a,b in zip(m,zip(*m)))
        total=sum(map(sum,m))
        assert 0<total<=D
        g=decode(k,r,True)
        orbit={code(g,p,True) for p in orders(range(k))}
        sums[k]+=len(orbit)*total
        z=forced(k,r,m,words[k,r])
        selected=complement(m,z)
        out=check_PD(m,selected)
        rec.append(dict(k=k,root=r,n=len(m),rank=len(selected),gram=digest(m),
                        excluded=sorted(set(range(len(m)))-set(selected)),**out))
    assert all(sums[k]==D for k in (0,2,4,6))
    assert len(rec)==48 and sum(z["rank"] for z in rec)==1668
    assert sum(z["n"]-z["rank"] for z in rec)==22
    result.update(blocks=rec,rank=1668,nullity=22,shift="1/1152921504606846976")

def main():
    fam=catalog()
    geometry(fam)
    joint,gram,alpha=accumulate(fam,x)
    disjoint(joint)
    psd(gram,alpha)
    print(json.dumps(result,indent=2,sort_keys=True))
if __name__=="__main__":
    main()

