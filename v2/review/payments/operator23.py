#!/usr/bin/env python3
"""Independent grouped and corrected two-anchor checks.
Read the packed rational maps, verify the block factors, rebuild all 410
endpoint arrays directly from the ordered histograms and compare to the
separate public summand stream.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from core import *

beta=Q(23,1000)
count=Counter()
def table(t,n):
    return [t.vec(n)for _ in range(4)],t.sint(),t.sint(),t.sint()
def part(t,n):
    return t.next(),t.frac(),t.vec(n*n),t.vec(n*n),t.vec(n*n)
def gram(t,n,q,part):
    s=t.next();r=t.next()
    decmat(count['anchors'],n,q,*part[2:],s,r,t.vec(r,False),t.vec(2*n*r))
    count['matrices']+=1

def projector(t,u,keys,atlas,ramp):
    code=t.next()
    assert code<45
    N=4 if code<7 else 6
    edges=t.next()
    assert cols(edges,N)==keys[code]
    dim=t.next()
    ix=t.vec(1<<N,False)
    plus=t.vec(dim,False)
    g=t.next()
    n=dim if N==4 else 1
    q=t.vec(n)
    assert 0<dim and max(ix)<dim and g>0 and max(plus)<=2*g
    l,h=t.frac(),t.frac()
    assert h>l and (not ramp or l>=Q(59,200))
    assert l*10000==u.next() and h*10000==u.next()
    low=part(t,n)
    corrected=t.next()
    assert corrected in (0,1)
    high=low if corrected else part(t,n)
    count['corrected'if corrected else 'two_maps']+=1
    count['arity%d'%N]+=1
    m=t.next()
    assert m>0
    values=[table(t,1<<N) for _ in range(2)]
    gram(t,n,q,low)
    if not corrected:gram(t,n,q,high)
    results=[]
    for s,plan,(rows,E,m0,m1)in zip((l,h),(low,high),values,strict=True):
        count['anchors']+=1
        root,a,X,J,V=plan
        assert root<=N
        y=s-((l+h)/2 if N==6 else l) if corrected else 0
        assert (E,m0,m1)==(m*m*2*beta,-m*m*y*s,m*m*y*(1-s))
        if ramp:H,L=Q(2,25),Q(37,500)
        elif N==4:H,L=7*beta/3,13*beta/6
        else:H=L=2*beta
        for i,k in enumerate(ix):
            x=Q(plus[k],2*g)
            d=2*x-1
            if root:
                r=x if i&(1<<(root-1)) else 0
                T=2*beta*(2*a-(1-2*r)*a*a)
            else:
                T=4*beta+H*d
            assert tuple(v[i]for v in rows)==(m*x,m*d,m*(s-4*beta+L*d+T),m*(s-4*beta+L*d-T))
            count['masks']+=1
        P,D,U,W=rows
        f={}
        def atom(i,j,e,z,h):
            k1,k2=(ix[z],ix[h]) if N==4 else (0,0)
            k=k1*n+k2
            a=(4*(P[i]*P[j]*e-E)-D[i]*U[j]-D[j]*U[i])*q[k1]*q[k2]
            b=(W[i]*W[j]+(m1 if e else m0))*X[k]
            return a+b+V[k]*D[i]*D[j]
        actual=[]
        for seq in atlas[code]:
            pay=0
            for point,ct in seq:
                if point not in f:f[point]=atom(*point)
                pay+=f[point]*ct
            actual.append(pay)
        assert actual==u.vec(410)
        results.append(actual)
    return (l,h,*results)
def parse(folder,atlas):
    keys=read_atlas()
    base=db/folder
    out={}
    for path in sorted(base.glob('D*.bin')):
        t=Reader(path,23083)
        u=Reader(base/('Q'+path.name[1:]),23084)
        n=t.next()
        assert n==u.next()
        out[path.stem[1:]]=[projector(t,u,keys,atlas,folder=='ramp')for _ in range(n)]
        t.stop()
        u.stop()
    return out

def link(folder,c,batches):
    path=src/folder.capitalize()/'Binder'
    for f in sorted(path.glob(c+'[0-9]*.lean')):
        s=f.read_text(encoding="utf-8-sig")
        groups=re.findall(r'values(\d+)',re.search(r'def book[^\n]+',s)[0])
        values=[x for k in groups for x in batches[k]]
        for k,r,flip in re.findall(r'⟨(\d+),(\d+),(false|true)⟩',s):
            assert int(r)>0
            yield int(f.stem[1:]),values[int(k)],int(r),flip=='true'

def applicable(folder,c,j):
    if folder=='ramp':return c in 'DE' and 1199<=j<1441
    if c in 'AB':return 1672<=j<2842
    if c in 'DE':return 1002<=j<1187
    return c=='F' and 1056<=j<1266

def run():
    atlas=[[]for _ in range(45)]
    for h in range(410):
        for k,raw in enumerate(tile(h)):
            items=Counter()
            for i,j,z,w,e,_,ct in raw:items[i,j,e,z,w]+=ct
            atlas[k].append(list(items.items()))
    stats={}
    for folder in ('operator','ramp'):
        count.clear()
        batches=parse(folder,atlas)
        seen=set()
        programs=[]
        for c in 'ABCDEF':
            l,h=map(Q,meta()[c]['support'])
            n=0
            sel=(a for a in ledger(c)if applicable(folder,c,a[1]['id']))
            for (ix,x),(b,pair,k,right)in zip(sel,link(folder,c,batches),strict=True):
                assert b<=ix<b+100
                seen.add(id(pair))
                a,v,A,B=pair
                if c in 'AB':
                    assert h==v
                    f,g,t=([0]*410,A,[2*z for z in B])if right else([2*z for z in A],B,[0]*410)
                    if c=='B':
                        assert l==(3*a+7*v)/10
                        y=[9*i+42*j+49*z for i,j,z in zip(f,g,t,strict=True)]
                        y+=[30*j+70*z for j,z in zip(g,t,strict=True)]
                        y+=[100*z for z in t]
                    else:
                        assert l==a
                        y=f+g+t
                elif c=='D':
                    assert l==a and h==(222*a+1013*v)/1235
                    y=[1235*i for i in A]+[222*i+1013*j for i,j in zip(A,B,strict=True)]
                else:
                    assert (a,v)==(l,h)
                    y=A+B
                assert x['nodes']==[j for j in range(len(y)//410)if c in 'BD' or any(y[410*j:410*j+410])] and [k*j for j in x['v']]==y,(c,x['id'])
                count['cells']+=len(y)
                n+=1
            programs.append(n)
        assert len(seen)==sum(map(len,batches.values()))==(980 if folder=='operator' else 242)
        stats[folder]=dict(count,by_program=programs,appearances=sum(programs))
    print(json.dumps(stats,indent=2))
if __name__=='__main__':run()
