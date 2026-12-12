"""Integer replay of the three-column certificate in Appendix B.
Python >= 3.10, standard library. Run without -O. No downloads or SDP.
The JSON is an untrusted choice of squares. Even the list of hosts is
computed from the definition of a triangle-free labelled graph.
"""
import json
from pathlib import Path
from itertools import permutations
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
V=tuple(range(7))
edges=[(i,j)for j in V for i in range(j)]
powers={(i,j):1<<b for b,(i,j) in enumerate(edges)}
def load():
    blocks={}
    for b in json.loads(Path(__file__).with_name('partition-squares.json').read_bytes()):
        r,h,tag,F=map(b.get,('r','key','tag','F'))
        k=(7-r)//2
        n=len(F)
        assert r in (1,3,5) and 0<=h<1<<(r*(r-1)//2)
        assert (r,h) not in blocks and n>0
        assert len(tag)==1<<(r*k+k*(k-1)//2)
        assert all(type(i)==int and 0<=i<n for i in tag)
        assert all(len(row)==n and all(type(x)==int for x in row) for row in F)
        blocks[r,h]=tag,[[sum(a*b for a,b in zip(x,y))for y in F]for x in F]
    assert len(blocks)==18
    return blocks

def all_graphs(n=7):
    if n==0:
        yield 0
        return
    m=n-1
    pairs=[(i,j)for i,j in edges if j<m]
    forbidden=[[powers[i,j]for i,j in pairs if ((s>>i)&(s>>j)&1)]for s in range(1<<m)]
    for g in all_graphs(m):
        for s,bad in enumerate(forbidden):
            if all(not(g & t)for t in bad):
                yield g | (s<<len(pairs))

def graph(x):
    A=[[0]*7 for _ in V]
    for i,j in edges:
        A[i][j]=A[j][i]=int(bool(x & powers[i,j]))
    return A

def bits(A,R,W):
    # First the cross edges in column order, then the edges within W.
    s=[A[i][j] for j in W for i in R]+[A[i][j]for l,j in enumerate(W)for i in W[:l]]
    return sum(t<<b for b,t in enumerate(s))

def energy(labels,A):
    x,y,z,t=labels
    # The four free positions are 3,4,5,6. The denominator is already cleared.
    c=-int(z==t==0)
    if A[3][4]:
        for j in (1,2,3):
            U=1-3*(j==z)
            if t==0:
                c+=6*U*((j==x and y==0)+(j==y and x==0))
            if x==y==0:
                c+=2*U*(1-3*(t==j))
    return c

multipliers=(6*5448623422,6*550535257,6027862,3*1452168419,3*16726823478)
def score(H,blocks):
    A=graph(H)
    g=0
    for r in (1,3,5):
        k=(7-r)//2
        R=V[:r]
        block=blocks.get((r,bits(A,(),R)))
        if block:
            tag,M=block
            g+=M[tag[bits(A,R,V[r:r+k])]][tag[bits(A,R,V[r+k:])]]
    a,b,c=A[:3]
    D=1-3*a[6]
    common=a[2]*a[3]*a[4]*a[5]
    v=[D*common*a[1],5*D*common*b[2]*b[3]*b[4]*b[5],0,0,0]
    if not(a[1] or a[2] or b[2]):
        v[2]=energy(a[3:],A)
    if a[1]:
        v[3]=energy([a[j] or 2*b[j]for j in V[3:]],A)
        if not (a[2]or b[2]):
            v[4]=energy([a[j] or 3*c[j] or 2*b[j]for j in V[3:]],A)
    return g,sum(x*y for x,y in zip(v,multipliers))

def check():
    blocks=load()
    todo=set(all_graphs())
    assert len(todo)==133501
    scores=[]
    # all permutations have equal multiplicity on each orbit
    orders=list(permutations(V))
    while todo:
        root=min(todo)
        A=graph(root)
        orbit={sum(A[p[i]][p[j]]<<e for e,(i,j)in enumerate(edges))for p in orders}
        assert orbit<=todo and len(orders)%len(orbit)==0
        todo.difference_update(orbit)
        G=C=0
        for H in orbit:
            g,c=score(H,blocks)
            G+=g
            C+=c
        m=len(orders)//len(orbit)
        value=m*(Q(G,36*10**14)+Q(C,6*10**6*len(orders)))
        assert value<0,(root,value)
        scores.append(value)
    assert len(scores)==107 and max(scores)==Q(-174998209249931,175000000000000)
    print(len(scores),'orbits. Maximum score',max(scores))

if __name__=='__main__':
    check()
