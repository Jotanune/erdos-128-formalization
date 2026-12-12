"""Independent exact check of the two kinds of sign elimination.

The only inputs are public certificate records and the grouped ledger.
Construct the 14-coordinate forms by polarization at basis sums.
The other forms are accumulated by rank, using rational weights.
Reconstruct all host values from roots and the three pair partitions.
Python 3.11+, standard library.
"""
import os
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[v]='1'
import argparse
from collections import Counter, defaultdict
from fractions import Fraction as Q
import gzip
import hashlib
from itertools import combinations as choose, combinations_with_replacement as pairs, permutations
import json
from math import gcd,lcm
from pathlib import Path
import zipfile

if not __debug__:raise RuntimeError('Assertions required')


def rawhash(data):
    return hashlib.sha256(data).hexdigest()


def digest(a):
    return rawhash(json.dumps(a,separators=(',',':'),allow_nan=False).encode())


def unpack(data):
    return json.loads(gzip.decompress(data) if data.startswith(b'\x1f\x8b') else data)


def follow(a,pointer):
    assert pointer[0]=='/'
    for step in pointer.split('/')[1:]:
        a=a[int(step)] if isinstance(a,list) else a[step]
    return a


def positive(A):
    """Positive pivots in forward order, with exact integer quotients."""
    n=len(A)
    assert n>0 and list(zip(*A))==list(map(tuple,A))
    prev=1
    for _ in range(n):
        diag=A[0][0]
        assert diag>0
        out=[]
        for z in A[1:]:
            w=[]
            for a,b in zip(z[1:],A[0][1:],strict=True):
                x,r=divmod(diag*a-z[0]*b,prev)
                assert r==0
                w.append(x)
            out.append(w)
        prev,A=diag,out
    return n


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


roots={0:(),3:((2,3),),4:((0,3),(1,2),(2,3)),5:((1,3),(2,3)),6:((0,3),(1,3),(2,3))}
signatures={k:tuple(v for v in range(16)if not any(v>>a&v>>b&1 for a,b in edges))
            for k,edges in roots.items()}
labels={k:tuple((a,b,e) for a,b in pairs(U,2)for e in ([0] if a&b else [0,1]))
        for k,U in signatures.items()}


def templates(book):
    """A four-subset, an isomorphism to a labelled template, and a pairing."""
    lookup={}
    for k,E in roots.items():
        edges=set(E)
        for perm in permutations(range(4)):
            key=tuple(int(tuple(sorted((perm.index(i),perm.index(j))))in edges)for i,j in choose(range(4),2))
            lookup.setdefault(key,[]).append((k,perm))
    idx={k:{v:i for i,v in enumerate(row)}for k,row in labels.items()}
    counters={k:[]for k in roots}
    for graph in book:
        adj=[[0]*8 for _ in range(8)]
        for p,(i,j) in enumerate(choose(range(8),2)):
            adj[i][j]=adj[j][i]=graph>>p&1
        hist={k:Counter()for k in roots}
        tested=0
        for subset in choose(range(8),4):
            edgecode=tuple(adj[i][j] for i,j in choose(subset,2))
            free=[v for v in range(8)if v not in subset]
            for k,perm in lookup.get(edgecode,()):
                head=[subset[i]for i in perm]
                s=[sum(adj[v][u]<<j for j,u in enumerate(head))for v in free]
                assert all(a in signatures[k]for a in s)
                def cell(i,j):
                    p,q=sorted((s[i],s[j]))
                    return idx[k][p,q,adj[free[i]][free[j]]]
                for i,j,m in ((1,2,3),(2,1,3),(3,1,2)):
                    x,y=sorted((cell(0,i),cell(j,m)))
                    hist[k][x,y]+=8
                tested+=24
        assert tested<=40320 and sum(sum(x.values())for x in hist.values())==tested
        for k,x in hist.items():counters[k].append(tuple((a,b,n)for (a,b),n in x.items()))
    return counters


def project(hist,A):
    return [sum(n*A[i][j]for i,j,n in row) for row in hist]


def primitive(v):
    g=gcd(*v)
    assert g>0 and min(v)<0<max(v)
    return [a//g for a in v]


zloc=list(pairs(range(4),2))
quadrics={}
for i,j in pairs(range(10),2):
    key=tuple(sorted(zloc[i]+zloc[j]))
    quadrics.setdefault(key,[]).append((i,j))
relations=sorted((i,j,*cells[0]) for cells in quadrics.values() for i,j in cells[1:])
assert len(quadrics)==35 and len(relations)==20
assert all(sorted(zloc[i]+zloc[j])==sorted(zloc[r]+zloc[s])for i,j,r,s in relations)


def chain(rec,hist,note):
    assert rec['inside']is True and 0<=rec['mark']<4
    C,T=rec['c'],rec['T']
    assert [len(x)for x in C]==[4,9,4,5,4]
    pivots=sum(positive(A) for A in C)
    assert len(T)==14 and list(zip(*T))==list(map(tuple,T))
    def amount(f):
        M=[[f[zloc.index(tuple(sorted((i,j))))]for j in range(4)]for i in range(4)]
        def tr(k,r=0,s=0):
            return sum(C[k][r+i][s+j]*M[i][j]for i in range(4)for j in range(4))
        d,q,p,rho,v=f[1],f[4],f[10],f[12],f[13]
        price=6000*p-276*f[0]
        # Heavy gap, retained trace, heavy sign.
        plus=(price-552*d-322*q)*tr(0)+price*tr(1)+552*d*tr(1,0,4)
        plus+=276*(d-2*f[6])*tr(1,4,4)+12000*v*dot(C[1][8][:4],M[1])
        plus+=6000*v*(d-2*f[6]+q)*C[1][8][8]+6000*d*tr(2)
        # Light gap with the last coordinate of the augmented form.
        minus=(price-1218*d-299*q)*tr(3)-6000*d*tr(4)
        minus+=(6000*rho-1770*f[0])*(2*dot(C[3][4][:4],M[1])+d*C[3][4][4])
        eq=6000*sum(w*(f[i]*f[j]-f[a]*f[b])for w,(i,j,a,b) in zip(rec['eq'],relations,strict=True))
        total=plus+minus+6000*dot([dot(row,f) for row in T],f)
        return total,total-2*plus-eq,total-2*minus+eq
    B=range(14)
    base=[[int(i==j) for i in B]for j in B]
    diag=list(map(amount,base))
    A,X,Y=([[0]*14 for _ in B]for _ in range(3))
    for i,j in pairs(B,2):
        val=amount([u+v for u,v in zip(base[i],base[j],strict=True)])
        for k,P in enumerate((A,X,Y)):
            P[i][j]=P[j][i]=val[k]-diag[i][k]-diag[j][k]
    pivots+=positive(X)+positive(Y)
    assert digest(A)==note['matrix']
    # Pair lifts are kept at twice their mass scale. Normalize by gcd only
    # after computing every eight-position weight.
    t,K=rec['type'],2*rec['scale']
    assert K>0
    data={}
    for a,x,q in zip(signatures[t],rec['x'],rec['q'],strict=True):
        p=K//2+x
        assert 0<=p<=K
        u=p if a>>rec['mark']&1 else 0
        data[a]=((K,2*x,2*q,u),(p,K-p,K,p-u))
    pol=[]
    for a,b,e in labels[t]:
        z,x=data[a]
        w,y=data[b]
        pol.append([z[i]*w[j]+z[j]*w[i]for i,j in zloc]+[2*e*x[i]*y[i]for i in range(4)])
    left=[[dot(v,row) for row in A]for v in pol]
    pair=[[dot(u,v)for v in pol]for u in left]
    full=project(hist[t],pair)
    assert gcd(*full)==note['divisor']
    v=primitive(full)
    assert digest(v)==note['primitive']
    return v,pivots


def vector(x,c=1,y=None):
    if y is None:return tuple(c*i for i in x)
    return tuple(i+c*j for i,j in zip(x,y,strict=True))


def joint(rule,hist,low):
    src=rule['input']
    k=src['t']
    sig=signatures[k]
    n=len(sig)
    mask=tuple(src['mask'])
    h,alpha=Q(src['h']),Q(src['alpha'])
    assert (h,alpha)==((Q(59,200),Q(191,500)) if low else (Q(3197,10000),Q(79,200)))
    assert Q(src['b'])==Q(23,1000) and Q(src['c'])==Q(4,27)
    assert h>Q(184,1000)
    y=1-2*alpha
    assert Q(46,1000)*(1+y)**2-h*y==(Q(10219,15625000)if low else Q(529,2500000))
    assert len(mask)==n and all(0<=x<=1 for x in mask)
    assert rule['scale']>0
    cells=[(sig.index(a),sig.index(b),e)for a,b,e in labels[k]]
    N=len(cells)
    assert N=={4:57,5:81,6:67}[k]
    one=(1,)*n
    def support(x):
        used=[m for m,w in zip(sig,x,strict=True) if w]
        return all(i&j for i,j in pairs(used,2))
    def sym(x,y=None,edge=False):
        if y is None:y=x
        return tuple(Q(x[i]*y[j]+x[j]*y[i],2) if e or not edge else Q()
                     for i,j,e in cells)
    def cost(x,y=None):return sym(x,y,True)
    instructions=[]
    def term(u,v,c=1):
        left=lcm(*(x.denominator for x in u))
        right=lcm(*(x.denominator for x in v))
        x=[int(a*left) for a in u]
        y=[int(b*right) for b in v]
        instructions.append((branch,Q(c*fee,2*rule['scale']*left*right),x,y))
    def take(z,t):
        return tuple(v if z>>j&1 else 0 for j,v in enumerate(t))
    categories=Counter()
    for branch,act,fee in rule['actions']:
        name,k0,*args=act
        categories[name]+=1
        assert branch in (-1,1) and k0 in (-1,1) and fee>0
        sign=branch*k0
        p=mask if k0==1 else vector(one,-1,mask)
        pm=vector(one,-1,p)
        heavy=p if sign==1 else pm
        d=vector(vector(p,2),-1,one)
        A=vector(cost(p),Q(-46,1000),sym(one))
        if name=='J':
            a=src['anchors'][args[0]]
            g=a['g']
            assert g>0 and tuple(a['p'])==vector(p,g)
            assert all(i>=0 for i in a['shifts'])
            U=tuple(Q(b*i,g)for i,b in zip(p,a['u'],strict=True))
            V=tuple(Q(b*i,g)for i,b in zip(pm,a['v'],strict=True))
            assert all(0<=x<=i and 0<=z<=1-i for i,x,z in zip(p,U,V,strict=True))
            # The capacity certificate is required on the active reserve.
            R0=U if sign==1 else V
            cover=a['shield'][0 if sign==1 else 1]
            assert len(cover)==5 and min(cover)>=0 and cover[4]+alpha*sum(cover[:4])<=Q(g,2)
            for i,t in enumerate(sig):
                omitted=g*(heavy[i]-R0[i])
                assert 0<=omitted<=cover[4]+sum(cover[j] for j in range(4) if t>>j&1)
            u,v=(Q(t,g)for t in a['shifts'])
            P=vector(vector(U,2),-u,d)
            S=vector(vector(V,2),v,d)
            lam=vector(a['lambda'],Q(1,g))
            # Common product, branch-dependent adjustment and two exactly
            # cancelling scalar products. No sign is assigned to P*S.
            term(sym(P,S),A)
            free=S if sign==1 else P
            term(sym(d,free),cost(p,R0),-2)
            term(sym(d,free),sym(d),Q(4*sign,27))
            term(sym(d,free),A,u if sign==1 else -v)
            term(sym(d,S),sym(lam,P),Q(sign,2))
            term(sym(d,P),sym(lam,S),Q(-sign,2))
            continue
        j=args.pop()
        assert -2<=j<n+4
        if j==-2:z=vector(d,sign)
        elif j==-1:z=one
        elif j<n:z=take(1<<j,one)
        else:z=tuple(alpha-(t>>(j-n)&1) for t in sig)
        if name=='B':
            assert sign==1
            term(sym(one,z),A)
            term(sym(one,z),sym(d,one),Q(-92,1000))
            term(sym(one,z),sym(d),Q(-46,1000))
        elif name=='L':
            assert sign==-1
            term(sym(one,z),A)
            term(sym(one,z),sym(d),Q(-46,1000))
            term(sym(d,z),cost(one),-1)
            term(sym(d,z),sym(one),Q(92,1000))
        elif name=='F':
            assert sign==1 and j==-1
            fixed=take(args[0],p)
            assert support(fixed)
            rest=vector(p,-1,fixed)
            budget=vector(one,-2,fixed)
            term(sym(rest,budget),A,2)
            term(sym(rest,d),sym(one),Q(-92,1000))
            term(sym(budget,d),cost(rest),-1)
        else:
            assert name in ('R','G','U')
            X=take(args[0],heavy)
            Y=take(args[1],heavy) if len(args)==2 else (0,)*n
            assert support(X) and support(Y)
            coef=Q(1,2)/alpha-1
            assert 0<=coef<=1 and alpha*(1+coef)==Q(1,2)
            V=vector(vector(heavy,-1,X),-coef,Y)
            assert all(0<=a<=b for a,b in zip(V,heavy,strict=True))
            if name=='U':
                assert j==-1
                term(sym(V),A,4)
                term(sym(d,V),cost(p,V),-4)
                term(sym(d),cost(V))
            else:
                term(sym(z,V),A,2)
                term(sym(z,d),cost(p,V),-2)
                if not support(V):
                    term(sym(z,d),sym(d),Q(4*sign,27))
    fac=rule['fac']
    g=fac['g']
    assert g>0
    K=lcm(g*g,*(c.denominator for s,c,x,y in instructions))
    def side(sign):
        F=fac['H' if sign==1 else 'J']
        assert len(F)==N
        D=[[dot(x,y)*(K//(g*g)) for y in F]for x in F]
        for s,c,x,y in instructions:
            if s!=sign:continue
            u=int(K*c)
            for i in range(N):
                if not x[i] and not y[i]:continue
                xx,yy=u*x[i],u*y[i]
                row=D[i]
                for j in range(i,N):
                    row[j]+=xx*y[j]+yy*x[j]
                    D[j][i]=row[j]
        return D
    A=side(1)
    B=side(-1)
    diff=[[a-b for a,b in zip(x,y,strict=True)]for x,y in zip(A,B,strict=True)]
    delta=max(sum(map(abs,x))for x in diff)
    for i in range(N):
        B[i][i]+=delta
        R=[b-a for b,a in zip(B[i],A[i],strict=True)]
        assert R[i]>=sum(abs(z)for j,z in enumerate(R)if i!=j)
    result=project(hist[k],B)
    return primitive(result),categories,dict(dimension=N,rank_H=len(fac['H'][0]),
        rank_J=len(fac['J'][0]),delta=str(Q(delta,K)),terms=len(instructions))


def orientations(base):
    out=[]
    for i in range(3):
        q=[0]*(3*410)
        q[410*i:410*(i+1)]=base
        out.append(q)
    return out


def all_records(folder,file):
    base='CODEX_NATIVE_RESEARCH/density/'
    sources={}
    with zipfile.ZipFile(file)as z:
        def load(fn):
            b=z.read(fn)
            sources[fn]=rawhash(b)
            return unpack(b)
        low=load(base+'S172/floor_physical.json.gz')['regions'][0]
        upper=load(base+'S173/roof_cert.json.gz')['regions'][0]
        wc=load(base+'S172G/charges.json')
        wu=load(base+'S173R/audit.json')['J4']['rows']
        book=load(base+'S43/replay.json')['catalogue']
        assert len(set(book))==len(book)==410
        hist=templates(book)
        need={}
        pivots=0
        counts=Counter()
        checks=[]
        for i in range(114):
            rule=low['m10'][3*i][2]
            assert all(low['m10'][3*i+j][1:]==[j,rule,2]for j in range(3))
            v,n=chain(rule,hist,wc['M10'][i])
            pivots+=n
            for j,row in enumerate(orientations(v)):need['A',2842+3*i+j]=row
        for small,rows in ((True,low['four']),(False,upper['four'])):
            for i,(_,rule) in enumerate(rows):
                v,c,h=joint(rule,hist,small)
                counts.update(c)
                checks.append(h)
                if small:
                    assert digest(v)==wc['J4'][i]['primitive']
                    for j,row in enumerate(orientations(v)):need['A',3184+3*i+j]=row
                else:
                    assert digest(v)==wu[i]
                    zero=[0]*410
                    need['E',1187+2*i]=v+zero
                    need['E',1188+2*i]=zero+v
                    need['D',1187+2*i]=primitive([1235*x for x in v]+[222*x for x in v])
                    need['D',1188+2*i]=zero+v
                    if i==2:need['C',21]=zero+v
        assert len(need)==415 and len(checks)==22 and sum(counts.values())==679
        seen={}
        panels={}
        meta=unpack((folder/'prices.json.gz').read_bytes())['programs']
        volume=0
        for i,name in enumerate('ABCDEF'):
            expected={k for k in need if k[0]==name}
            if not expected:continue
            ix=meta[i]['index']
            assert ix['program']==name
            src=load(ix['source'])
            with gzip.open(folder/('terms/'+name+'.jsonl.gz'))as lines:
                for text in lines:
                    item=json.loads(text)
                    key=name,item['id']
                    if item['kind']!='price' or key not in expected:continue
                    p=meta[i]['prices'][key[1]]
                    rate=follow(src,p['rate_pointer'])
                    assert rate==item['fee']==p['rate'] and rate>0 and key not in seen
                    assert item['v']==need[key] and gcd(*item['v'])==1
                    cap=max(map(abs,item['v']))
                    assert (item['num'],item['den'])==Q(rate,10**14*cap).as_integer_ratio()
                    seen[key]=digest(item['v'])
                    volume+=len(item['v'])
            assert expected<=seen.keys()
            panels[name]=dict(rows=len(expected), vectors_sha256=digest([seen[k]for k in sorted(expected)]))
        assert set(need)==set(seen)
        assert pivots==114*(26+28)
    return dict(graph_templates={k:len(v)for k,v in labels.items()},rows=len(seen),cells=volume,
                first_policies=114,positive_pivots=pivots,identically_zero_products=len(relations),
                second_policies=len(checks),actions=counts,matrices=checks,
                programs=panels,sources=sorted(sources.values()))


if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('--supplement',required=True,type=Path)
    a.add_argument('--archive',required=True,type=Path)
    opt=a.parse_args()
    print(json.dumps(all_records(opt.supplement,opt.archive),sort_keys=True,indent=2))

