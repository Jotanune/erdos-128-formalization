#!/usr/bin/env python3
"""Independent evaluation of direct prices, from original anchors to all terms."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from core import *

from math import comb
from functools import lru_cache

track=Counter()
def bernstein(v,l,u,s):
    # Evaluate a symmetric multi-affine blossom at each mixture of endpoints.
    return tuple(sum(c*s**(4-j)*(12//comb(4,j))*sum(comb(f,i)*comb(4-f,j-i)*u**i*l**(j-i)
               for i in range(j+1)) for j,c in enumerate(v)) for f in range(5))
def bisect(cs,k=0):
    if min(cs)>=0:
        track[k]+=1
        return
    assert k<19,(k,cs)
    left,right=[],[]
    for h in range(5):
        left.append(cs[0]<<(4-h))
        right.append(cs[-1]<<(4-h))
        cs=tuple(a+b for a,b in zip(cs,cs[1:]))
    bisect(left,k+1)
    bisect(right,k+1)
def valid(raw):
    z,b,s,A,K,k,c=raw
    m=2*b-c;D=4*b+k-K;Y=4*b+k+K-s
    assert k>=0
    bisect(bernstein([m,D-m,A-D+4*b,-A],0,1,5))
    bisect(bernstein([m,Y-m,A-Y+4*b,-A-3*z,3*z],0,1,5))
    bisect(bernstein([12*m+b,12*D+2*b,12*A+25*b],1,5,5))
    bisect(bernstein([12*m,12*Y+b,12*A+50*b,25*b-36*z],20,33,100))
    bisect(bernstein([12*m,12*Y+b,12*A+25*b],33,100,100))
def schedules():
    out=[]
    for f in sorted((db/'quotes').glob('Quotes*.bin')):
        assert int(f.stem[6:])==len(out)
        t=Reader(f,23001)
        def point():
            h=t.next()
            raw=tuple(t.sint()for _ in range(7))
            z,b,s,A,K,k,c=raw
            assert z>0 and b*1000==23*16*z
            if h:
                assert h<=6 and A<8*z and K>0 and k==c==0
            else:
                valid(raw)
            return (h,tuple(Q(a,16*z)for a in (b,s,A,K,k,c)))
        for _ in range(t.next()):
            l,u,n,a,b=(t.next()for _ in range(5))
            l,u=Q(l,10000),Q(u,10000)
            left,right=point(),point()
            assert a>0 and l<u and left[1][1]==l and right[1][1]==u
            shape=t.next()
            assert shape in (0,1)
            item=[left,right]
            if shape:
                i,j=t.next(),t.next()
                choice=point()
                assert min(i,j)>0 and choice[1][1]*(i+j)==j*l+i*u
                item.append(choice)
            else:
                i=j=0
            out.append((n,l,u,a,b,i,j,item))
        t.stop()
    assert len(out)==3730
    return out

def pricing(g,row):
    h,(b,s,A,K,k,c)=row
    if not h:
        return (1,-2*g*K,4*A,-4*g*g*c,2*k,0,0,0)
    den=(1-2*A)**2
    P=K+2*b
    T=-2*b/den
    U=g*(s-4*b+T*(1-4*A))
    return (1,-2*g*(s-4*b)+P*U/K,-8*b+P*P/K,-8*g*g*b+U*U/K,0,U*T/K,P*T/K,T*T/K)
def plans(letter):
    for f in sorted((db/'charge').glob(letter+'*.bin')):
        block=int(f.stem[1:])
        t=Reader(f,23047)
        for _ in range(t.next()):
            i,s,a=t.next(),t.next(),t.next()
            assert min(a,s)>0
            anchors=[(t.next(),tuple(t.sint()for _ in range(8))) for _ in range(3)]
            yield block,i,s,a,anchors
        t.stop()
def score(v,w):
    return sum(a*b for a,b in zip(v,w,strict=True))
def run():
    data=fields()
    m=layout()
    columns=list(zip(*(saved(h)for h in range(410)),strict=True))
    rules=schedules()
    assert sum(len(t[-1])for t in rules)==9132
    used=Counter()
    result={}
    for c,count in zip('ABCDEF',(1672,1672,0,1002,1002,1056),strict=True):
        values=(p for p in ledger(c)if p[1]['family']=='rules')
        l,r=map(Q,meta()[c]['support'])
        n=nc=0
        for (ix,x),(block,i,s,a,anchors)in zip(values,plans(c),strict=True):
            assert block<=ix<block+100 and x['id']==n
            F,L,R,first,second,b,d,item=rules[i]
            assert x['nodes']==list(range(len(item))) and len(x['v'])==410*len(item)
            assert x['fee']==(second if c in 'BE' else first)>0
            used[i]+=1
            g=data[F][3]
            vectors=[]
            for (p,v),(h,params)in zip(anchors[:len(item)],item,strict=True):
                assert m[p][:2]==(F,h) and h<=data[F][0]
                assert v==tuple(s*u for u in pricing(g,(h,params)))
                vectors.append([score(v,w) for w in columns[p]])
            if b:
                assert c in 'AB' and R==r
                left,right,mid=vectors
                form=[x*2*b for x in left]+[x*(b+d) for x in mid]+[x*2*d for x in right]
                if c=='B':
                    assert l==(3*L+7*R)/10
                    f,g,h=form[:410],form[410:820],form[820:]
                    form=([9*x+42*y+49*z for x,y,z in zip(f,g,h,strict=True)]+
                          [30*y+70*z for y,z in zip(g,h,strict=True)]+[100*z for z in h])
                else: assert l==L
            else:
                assert c in 'DEF' and L==l
                left,right=vectors
                if c=='D':
                    assert r==(222*L+1013*R)/1235
                    form=[1235*x for x in left]+[222*x+1013*y for x,y in zip(left,right,strict=True)]
                else:
                    assert r==R
                    form=left+right
            assert form==[a*y for y in x['v']],(c,i)
            nc+=len(form)
            n+=1
        assert n==count
        result[c]={'rules':n,'cells':nc}
    assert used==Counter({i:1+int(t[4]>0)for i,t in enumerate(rules)})
    print(json.dumps(dict(rules=len(rules),appearances=sum(used.values()),anchor_visits=9132,
        cells=sum(x['cells']for x in result.values()),programs=result,positive_bernstein_leaves=track,
        max_depth=max(track)),indent=1))
if __name__=='__main__': run()
