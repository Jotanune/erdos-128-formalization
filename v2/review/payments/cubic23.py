#!/usr/bin/env python3
"""Independent audit of 240 cubic completions. No solver or emitter."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from core import *

from functools import lru_cache

count=Counter()
dot=lambda A,B:sum(x*y for x,y in zip(A,B,strict=True))
@lru_cache(maxsize=24)
def compressed(code,idx):
    def group(raw):
        bag=Counter()
        for i,j,z,w,e,_,ct in raw:
            bag[idx[i],idx[j],idx[z],idx[w],e]+=ct
        return tuple(bag.items())
    return [group(raw)for raw in atlas[code]]
def rule(t,u):
    code,G,n=t.next(),t.next(),t.next()
    assert code<7 and cols(G,4)==keys[code]
    idx,plus,H,q0=t.vec(16,False),t.vec(n,False),t.next(),t.vec(n)
    assert 0<n and max(idx)<n and H>0
    root,ch,cl,b=t.next(),t.sint(),t.sint(),t.sint()
    assert root<=4 and ch*250<=21*H and cl*500<=37*H and b*1000==23*H
    def vec(k):
        assert k==t.next()
        return t.vec(k)
    x,p,m,q,v,tax,N,D=[vec(k)for k in [n]*6+[n*n]*2]
    assert q0==q and all(0<=p[i]<=H and plus[i]==2*p[i] and x[i]==2*p[i]-H and abs(x[i])<=tax[i] for i in range(n))
    count['masks']+=16
    for j,k in enumerate(idx):
        assert m[k]>=H-2*p[k]*((j>>max(root-1,0))%2)
    panels=[(t.sint(),[t.sint(),t.sint()],vec(n**3),vec(n**3)) for _ in range(2)]
    lo,hi=panels[0][0],panels[1][0]
    assert lo*10000==H*u.next() and hi*10000==H*u.next()
    assert 59*H<=200*lo and lo<hi
    assert panels[0][1]==[0,0]
    assert all(c*(hi-lo)==H*(e*H-hi)for e,c in enumerate(panels[1][1]))
    def split(a):return [a[j:j+n]for j in range(0,len(a),n)]
    N,D=split(N),split(D)
    ts=list(itertools.product(range(n),repeat=3))
    def pos(i,j,k):return (i*n+j)*n+k
    for h,(i,j,k)in enumerate(ts):
        assert 2*(panels[1][2][h]-panels[0][2][h])==D[i][k]+D[j][k]
    count['recipes']+=1
    count['marked']+=int(root!=0)
    count['triples']+=len(ts)
    results=[]
    for s,coef,Z,E in panels:
        U=split(Z)
        raw=[]
        total=[]
        for i,j,k in ts:
            Y=((s-4*b)*H+cl*x[i])*q[j]*q[k]
            T=(2*b*(2*H*q[j]*v[k]-m[i]*v[j]*v[k])if root else (4*b*H+ch*x[i])*q[j]*q[k])
            raw.append(Y-T-H*H*dot(N[i],U[j*n+k]))
            total.append(Y+T)
        for h,z in enumerate(ts):
            assert abs(sum(raw[pos(*a)]for a in itertools.permutations(z)))<=6*E[h]
        count['symmetric_tests']+=len(ts)
        dN=[[dot(a,b)for b in N]for a in N]
        dD=[[dot(a,b)for b in D]for a in D]
        @lru_cache(None)
        def entry(i,j,k,l,e):
            y=pos(j,k,l)
            return (4*H*(e*p[i]*p[j]-2*b*H)*q[k]*q[l]
              -2*x[i]*total[y]+H*x[i]*x[j]*dN[k][l]
              +H**3*dot(U[i*n+j],U[k*n+l])+2*tax[i]*E[y]+H*H*coef[e]*dD[k][l])
        actual=[sum(entry(*arg)*ct for arg,ct in view)for view in compressed(code,tuple(idx))]
        assert actual==u.vec(410)
        results.append(actual)
    return (Q(lo,H),Q(hi,H),*results)
def joints(c,batches):
    path=src/'Cubic/Binder'
    for f in sorted(path.glob(c+'[0-9]*.lean')):
        s=f.read_text(encoding="utf-8-sig")
        groups=re.findall(r'amount(\d+)',re.search(r'def book[^\n]+',s)[0])
        values=[x for k in groups for x in batches[k]]
        for k,r,flip in re.findall(r'⟨(\d+),(\d+),(false|true)⟩',s):
            assert int(r)>0
            yield int(f.stem[1:]),values[int(k)],int(r),flip=='true'
def run():
    global atlas,keys
    keys=read_atlas()
    atlas=[[]for _ in range(7)]
    for h in range(410):
        for k,raw in enumerate(tile(h)[:7]):atlas[k].append(raw)
    base=db/'cubic'
    batches={}
    for path in sorted(base.glob('D*.bin')):
        t=Reader(path,23086)
        u=Reader(base/('Q'+path.name[1:]),23084)
        n=t.next()
        assert n==u.next()
        batches[path.stem[1:]]=[rule(t,u)for _ in range(n)]
        t.stop()
        u.stop()
    seen=set()
    programs=[]
    for c in 'DF':
        l,h=map(Q,meta()[c]['support'])
        n=0
        low,high=(1445,1765)if c=='D'else(1266,1346)
        sel=(a for a in ledger(c)if low<=a[1]['id']<high)
        for (ix,x),(b,pair,k,right)in zip(sel,joints(c,batches),strict=True):
            assert b<=ix<b+100
            seen.add(id(pair))
            a,v,A,B=pair
            if c=='D' and x['id']<1605:
                assert Q(59,200)<=l<h<=a
                active=[j for j in range(2)if any(x['v'][410*j:410*j+410])]
                assert active
                y=[z for j in range(2) for z in (A if j in active else [0]*410)]
                count['lower']+=1
            elif c=='D':
                assert l==a and h==(222*a+1013*v)/1235
                y=[1235*i for i in A]+[222*i+1013*j for i,j in zip(A,B,strict=True)]
                count['sheared']+=1
            else:
                assert (a,v)==(l,h)
                y=A+B
                count['tail']+=1
            assert x['nodes']==[0,1] and [k*j for j in x['v']]==y,(c,x['id'])
            count['cells']+=len(y)
            n+=1
        programs.append(n)
    assert len(seen)==sum(map(len,batches.values()))==240
    print(json.dumps(dict(count,by_program=dict(zip('DF',programs)),appearances=sum(programs)),indent=2))
if __name__=='__main__':run()
