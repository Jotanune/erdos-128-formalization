"""Independent check from the printed tables, using rational Newton interpolation."""
from fractions import Fraction as Q
import hashlib, json
from itertools import permutations

if not __debug__: raise RuntimeError("Enable assertions")
basis = ('r', 'rr', 'rx', *'xyzumhabcw')
def tables(v,g,s,k):
    # Evaluate each basis vector independently; no graph reduction code.
    for name in basis:
        r,rr,rx,x,y,z,u,m,h,a,b,c,w = (Q(t==name) for t in basis)
        C,N,H=v-3+3*g,v-Q(3,2),Q(1,2)-g
        U=m-2*s*b+s*s*(y-a)
        V=m-w-2*s*(b-m)+s*s*(y-a-b)
        delta=2*s*(b-c)+s*s*(rx-b-y+a)
        G=3*(x-2*y-rx+a+2*b)+6*(rr-z-2*rx+2*b+c)
        GL=6*z+3*rx-6*b-12*c+9*m
        L=3*(u-2*m+w)+6*(c-h)
        cost=(g*g*G-2*g*GL+6*g*v*b+L-6*v*m+v*v*w
              -2*k*(C*U-2*N*V-2*H*delta)/(1-s)**2+k*k*a)
        E=[r-2*x,rr-2*z,x-y-z,z-u,rx-2*b,rx-b-c,c-m,(y+z-a-3*b)/2,(b+c-2*m)/2,(m-w+h)/2]
        alt=[y-z-a+b,b-c,m-w-h]
        yield name, cost, E, alt

def evaluate(A,u):
    n=len(u)
    return sum((1 if i==j else 2)*u[i]*u[j]*A[n*i-i*(i-1)//2+j-i] for i in range(n)for j in range(i,n))

def subtract(v,g,s,k,R,i,j,target):
    T=dict((n,(c,M,F))for n,c,M,F in tables(v,g,s,k))
    q=6+T['w'][0];z=q/2-6;f=-(T['m'][0]+T['w'][0])/2
    ell=f/q
    H=3+2*R*(s*q-f)
    y=[R*(ell-s),-i,i-ell,Q(1)]
    x=[j,Q(1)]
    left={n:H*target.get(n,Q(0))-c-q*evaluate(M,y)-z*evaluate(F,x)for n,(c,M,F) in T.items()}
    for n in ('m','h','w','u'):assert left.pop(n)==0,(n,left[n])
    return left,q,H

def minor(A,m):
    v=Q(0)
    for p in permutations(range(m)):
        sign=(-1)**sum(p[i]>p[j]for i in range(m)for j in range(i+1,m))
        for i,j in enumerate(p): sign*=A[i][j]
        v+=sign
    return v

def low():
    r,q,H=subtract(Q(37,10),Q(4,25),0,0,0,Q(169,500),-Q(113,500),
        {'z':-Q(99,100),'y':-Q(1,100),'u':1,'x':Q(69,500)-Q(2,25),'rr':Q(2,25),'rx':Q(2,25)})
    assert r['r']==0 and q>12 and H==3
    x,y,z,a,b,c,d,e=(r[n]for n in ('x','y','z','a','b','c','rr','rx'))
    m=Q(49,1000)
    A=[[x,y/2,z/2,0],[y/2,a,b/2,-m],[z/2,b/2,c,e/2+m],[0,-m,e/2+m,d]]
    D=[minor(A,i+1)for i in range(4)]
    assert x==Q(243,2500) and d==Q(54,625)
    assert all(v>w for v,w in zip(D,[Q(9,100),Q(13,1000),Q(14,1000),Q(5,10**6)]))
    return list(map(str,D))

def polynomial(t,second):
    A=t*t+3*t+1;B=t*(t+3)**2;P=t*(t+2);R=A/B
    s=(t+1)/A;v=t+2;g=(2*t+1)/(3*A);k=(1-s)/A
    i,j,K=((3-t)/5,(19-12*t)/20,Q(2,25)) if second else ((4-t)/6,(9-6*t)/10,Q(3,2)*(R-Q(21,100)))
    F=(1-2*R)*s
    c,Q0,M=subtract(v,g,s,k,R,i,j,
       {'z':-Q(99,100),'y':-Q(1,100),'u':1,'x':F-K,'rr':K})
    q=Q0*P
    c0=c['rr']+c['r']/R
    X=c['x']+R*c['rx']
    U=c['a']+c['b']+c['c']
    v00=X+R*(c['y']+c['z'])+2*R**2*U
    assert c0+v00-R**2*U==0
    Y,Z,b=c['y']/2,c['z']/2,c['b']/2
    H=[[v00,Y,Z],[Y,c['a'],b],[Z,b,c['c']]]
    scale=P*A**5*q*B**5
    L=[[x*scale for x in row]for row in H]
    values=[q-12*P,P*B*M,A*(Q(1,2)-g),A*(t+3)*(3*t+3)-(2*t+3)*B]
    values.extend(minor(L,i)for i in (1,2,3))
    return values

def interpolate(vals):
    # Newton forward differences at consecutive integers.
    c=[Q(0)]*len(vals)
    d=[Q(1)]
    for i in range(len(vals)):
        for j,t in enumerate(d):c[j]+=t*vals[0]
        d=[(u-i*v)/(i+1)for u,v in zip([Q(0)]+d,d+[Q(0)])]
        vals=[v-u for u,v in zip(vals,vals[1:])]
    return c

def band(second):
    a=Q(61,100);b=Q(313,200) if second else Q(2)
    degrees=[4,6,2,4,33,70,105]
    grid=[polynomial((a+b*i)/(1+i),second)for i in range(120)]
    answers=[]
    for row,n in enumerate(degrees):
        points=[(1+i)**n*v[row]for i,v in enumerate(grid)]
        coeffs=interpolate(points[:n+1])
        assert min(coeffs)>0
        assert coeffs[0]==polynomial(a,second)[row] and coeffs[-1]==polynomial(b,second)[row]
        for j in range(n+1,120):
            assert sum(x*j**i for i,x in enumerate(coeffs))==points[j]
        answers.append((n,str(min(coeffs)),hashlib.sha256(str(coeffs).encode()).hexdigest()))
    return answers

def cubic():
    for t in map(Q,range(4)):
        a,b=t-Q(11,50),Q(2,5)-t
        assert 20*t**3-(4-6*t*t)*Q(3,2)*(t-Q(21,100)) == (
            Q(39329,1458)*b**3+Q(17,486)*a*b**2+Q(3640,243)*a*a*b+Q(51700,729)*a**3)
    return True

if __name__=="__main__":
    print(json.dumps(dict(low=low(),first=band(False),second=band(True),cubic=cubic()),indent=2))

