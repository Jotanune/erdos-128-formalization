#!/usr/bin/env python3
"""Independent equality and degeneracy checks. All arcs are ordered."""
from fractions import Fraction as Q
import hashlib,json,itertools
if not __debug__:raise RuntimeError('Assertions required')
def points():
    rows=[]
    g=(0,1,5,6,7,9,11)
    for shift in range(12):
        mask=sum(1<<(shift+k)for k in g)
        rows.append(mask|(((mask.bit_count())%2)<<23))
    words=[0]
    for v in rows:words.extend([v^x for x in words])
    blocks=sorted({w>>2 for w in words if w.bit_count()==8 and w%4==3})
    assert len(set(words))==4096 and len(blocks)==77
    assert {u.bit_count()for u in blocks}=={6}
    assert all(sum((u&mask)==mask for u in blocks)==1 for mask in
               (sum(1<<j for j in c)for c in itertools.combinations(range(22),3)))
    def adj(i,j):
        i,j=sorted((i,j))
        if i==0:return 1<=j<=22
        if i<=22:return j>22 and (blocks[j-23]>>(i-1))%2!=0
        return blocks[i-23]&blocks[j-23]==0
    return adj
def example(n,k,m,A):
    v=range(n)
    nbr=[{j for j in v if A(i,j)}for i in v]
    assert all(len(s)==k and i not in s and all(i in nbr[j]for j in s)for i,s in enumerate(nbr))
    C=[[len(s&t)for s in nbr]for t in nbr]
    assert all(C[i][j]==(k if i==j else 0 if j in nbr[i]else m) for i in v for j in v)
    r=Q(k,n);x=Q(sum(len(s)**2 for s in nbr),n**3)
    path=Q(sum(k-len(nbr[i]&nbr[j]) for b in v for i in nbr[b]for j in nbr[b]),n**4)
    u=Q(sum(z*z for row in C for z in row),n**4)
    assert r*r==x and path+u==r*x
    F=path/x
    assert u==(r-F)*r**2==r*r/n+Q(m,n)**2*(1-r-Q(1,n))
    assert F<Q(15811580413566,10**14)
    if n==5:assert r==Q(2,5) and F==Q(1,10)
    else:
        t=Q(1 if n==16 else 2)
        assert k==t*(t*t+3*t+1) and n==t*t*(t+3)**2 and m==t*(t+1)
        assert F==(1-2*r)*(t+1)/(t*t+3*t+1)
    return dict(order=n,degree=k,mu=m,r=str(r),F=str(F),cycle=str(u),induced_path=str(path),mean_half_cost=str(r/8-u/(4*r)))
def sample(w,M):
    order=range(len(w))
    E=lambda step,f:sum(f(*t)*prod(w[j]for j in t)for t in itertools.product(order,repeat=step))
    assert sum(w)==1 and min(w)>=0
    assert all(M[i][j]==M[j][i] and 0<=M[i][j]<=1 for i in order for j in order)
    assert E(3,lambda i,j,k:M[i][j]*M[j][k]*M[k][i])==0
    d=[E(1,lambda j:M[i][j])for i in order]
    p=[[E(1,lambda k:M[i][k]*M[j][k])for j in order]for i in order]
    r=E(1,lambda i:d[i]);x=E(1,lambda i:d[i]**2)
    y=E(1,lambda i:d[i]**3)
    z=E(2,lambda i,j:d[i]*d[j]*M[i][j])
    u=E(2,lambda i,j:p[i][j]**2)
    den=E(3,lambda i,j,k:M[i][j]*M[j][k]*(1-M[i][k]))
    num=E(4,lambda i,j,k,l:M[i][j]*M[j][k]*M[k][l]*(1-M[i][k])*(1-M[i][l])*(1-M[j][l]))
    assert den==x and num==z-u
    V=x-r*r;J=y-z
    assert V>=0 and J>=0
    if V:assert u>=x*x+((z-2*r*x+r**3)/V)**4
    if x:assert num+Q(2,25)*V+J/100<Q(15811580413566,10**14)*x
    else:assert not num and not u and not r and not V and not J
    return dict(r=str(r),V=str(V),J=str(J),p3=str(x),p4=str(num),c4=str(u))
from math import prod
five=lambda i,j:(i-j)%5 in(1,4)
clebsch=lambda i,j:(i^j).bit_count()in(1,4)
sr=[example(5,2,1,five),example(16,5,2,clebsch),example(100,22,6,points())]
classes=[0,0,1,1,2,3,4,0]
w=[Q(v,50)for v in [4,6,3,7,10,10,10,0]]
A=[[Q(five(i,j))for i in classes]for j in classes]
a=sample(w,A)
assert a['p4']==sr[0]['induced_path'] and a['c4']==sr[0]['cycle']
A[-1][-1]=Q(1,3)
assert sample(w,A)==a
for i in range(len(w)):A[-1][i]=A[i][-1]=0
assert sample(w,A)==a
A[3][5]=A[5][3]=Q(0)
A[2][4]=A[4][2]=Q(2,3)
A[1][3]=A[3][1]=Q(1,2)
b=sample(w,A)
c=sample(w,[[Q(0)]*len(w)for _ in w])
print(json.dumps(dict(examples=sr,replicated=a,fractional=b,empty=c),indent=2))

