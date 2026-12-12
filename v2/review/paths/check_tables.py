"""Independent check of all 28 entries via a full-rank evaluation map.
All the claimed expansions use at most five independent positions and no
repeated edge between positions. Empty edges have coefficient zero. Thus
each difference lies in a linear space of dimension at most thirteen
after imposing triangle-freeness. We separate by direct evaluations.
"""
from fractions import Fraction as Q
from itertools import combinations as choose, combinations_with_replacement as pairs, product, permutations
import json
if not __debug__: raise RuntimeError("Enable assertions")

I=range(5)
E=list(choose(I,2))
def graph(mask):
    return [[int(i!=j and (mask>>E.index(tuple(sorted((i,j)))))&1)for j in I]for i in I]
def code(W,p):
    return sum(W[p[i]][p[j]]<<k for k,(i,j)in enumerate(E))
def get():
    forms=[]
    count=0
    for m in range(1,1<<10):
        W=graph(m)
        if any(W[i][j]*W[i][k]*W[j][k]for i,j,k in choose(I,3)):continue
        count+=1
        if min(code(W,p)for p in permutations(I))==m:forms.append(m)
    assert len(forms)==13
    return count,forms

def check(W):
    pi=[Q(1,5)]*5
    def integral(f,n):
        out=Q(0)
        for t in product(I,repeat=n):
            y=f(*t)
            for i in t:y*=pi[i]
            out+=y
        return out
    d=[integral(lambda j:W[i][j],1) for i in I]
    p=[[integral(lambda k:W[i][k]*W[j][k],1)for j in I]for i in I]
    e=[integral(lambda j:W[i][j]*d[j],1) for i in I]
    r,x,y,a=[integral(lambda i:d[i]**k,1) for k in range(1,5)]
    z=integral(lambda i:d[i]*e[i],1)
    u=integral(lambda i,j:p[i][j]**2,2)
    m=integral(lambda i,j:d[i]*p[i][j]**2,2)
    h=integral(lambda i,j,k:p[i][j]*p[i][k]*W[j][k],3)
    w=integral(lambda i,j:p[i][j]**3,2)
    b=integral(lambda i:d[i]**2*e[i],1)
    c=integral(lambda i:e[i]**2,1)

    for s in map(Q,(-1,0,1)):
        for f,t in [
            (lambda i,j:d[i],m-2*s*b+s*s*(y-a)),
            (lambda i,j:d[i]-p[i][j],m-w-2*s*(b-m)+s*s*(y-a-b)),
            (lambda i,j:d[j]-d[i],2*s*(b-c)+s*s*(r*x-b-y+a))]:
            assert integral(lambda i,j:(1-W[i][j])*f(i,j)*(p[i][j]-s*d[i])**2,2)==t

    A=[Q(0)]*19
    for i,j,k in product(I,repeat=3):
        mass=pi[i]*pi[j]*pi[k]*(1-W[i][j])*(1-W[i][k])
        if not mass:continue
        if W[j][k]:
            Y=[1,d[i],(d[j]+d[k])/2,(p[i][j]+p[i][k])/2]
            Z=[d[j]-d[k],p[i][j]-p[i][k]]
            for l,(v,t)in enumerate(pairs(Y,2),6):A[l]+=mass*v*t
            for l,(v,t)in enumerate(pairs(Z,2),16):A[l]+=mass*v*t/2
        else:
            H=[d[i]+d[j]+d[k],p[i][j]+p[i][k]+p[j][k],
               integral(lambda a:W[i][a]*W[j][a]*W[k][a],1)]
            for l,(v,t)in enumerate(pairs(H,2)):A[l]+=mass*v*t
    assert A==[3*(x-2*y-r*x+a+2*b)+6*(r*r-z-2*r*x+2*b+c),
               6*z+3*r*x-6*b-12*c+9*m,3*b,3*(u-2*m+w)+6*(c-h),3*m,w,
               r-2*x,r*r-2*z,x-y-z,z-u,r*x-2*b,r*x-b-c,c-m,(y+z-a-3*b)/2,
               (b+c-2*m)/2,(m-w+h)/2,y-z-a+b,b-c,m-w-h]
    return [r,r*r,r*x,x,y,z,u,m,h,a,b,c,w]

def det(A):
    value=Q(1)
    for k in range(len(A)):
        i=next(i for i in range(k,len(A))if A[i][k])
        if k!=i:
            A[k],A[i]=A[i],A[k];value*=-1
        p=A[k][k];value*=p
        for i in range(k+1,len(A)):
            A[i]=[x-y*A[i][k]/p for x,y in zip(A[i],A[k])]
    return value

n,F=get()
val=det([check(graph(m))for m in F])
assert val!=0
print(json.dumps(dict(nonempty_labelled=n,representatives=F,determinant=str(val),checked_entries=28),indent=2))
