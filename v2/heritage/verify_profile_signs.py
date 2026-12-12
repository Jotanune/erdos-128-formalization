"""Independent exact-arithmetic replay for the complementary mass profile.

Run with Python 3.10+ and the standard library. All input here is transcribed
from the table and formulas in the article. The sign routine recovers the
degree-three Bernstein coefficients by interpolation, without accessing the
previous subdivision or any certificate used by the formal proof.
"""
from fractions import Fraction as F
import hashlib
import json


def digest(obj):
    return hashlib.sha256(json.dumps(obj, sort_keys=True, default=str).encode()).hexdigest()


def cubic(f, l, h):
    """Recover Bernstein weights using values at x=0, 1/3, 2/3, 1."""
    assert l < h
    y0, y1, y2, y3 = tuple(f(l+(h-l)*F(i,3)) for i in range(4))
    a = 27*y1-8*y0-y3
    c = 27*y2-y0-8*y3
    B = y0, (2*a-c)/18, (2*c-a)/18, y3
    assert all(isinstance(z, F) for z in B)
    assert 8*f((l+h)/2) == B[0]+3*B[1]+3*B[2]+B[3]
    return B


def check(f,l,h,accept,cuts,depth=0):
    assert depth < 8
    B = cubic(f,l,h)
    if min(B) < 0:
        cuts.append((l,h))
        check(f,l,(l+h)/2,accept,cuts,depth+1)
        check(f,(l+h)/2,h,accept,cuts,depth+1)
    else:
        accept.append((l,h,B))


def audit():
    b=F(23,1000)
    k=F(2,25)
    r=8*b
    assert r*r/((1-r)**2+r/2)==F(1058,23683)>F(1,25)
    assert r < F(1,2)
    # Derivative of r^2/(1 - 3r/2 + r^2) has numerator r(2-3r/2).
    assert min(2-F(3,2)*x for x in (r,F(1,2)))>0
    T=lambda j,u: 2*b+4*b*u+j*u*u
    mass=lambda u: (1+u)/2
    # Compare polynomials of degree at most two at three distinct points.
    for u in [F(0),F(1,2),F(1)]:
        A=4*b+2*k*u
        B=4*b+k*u
        assert A>k
        assert 2*(1+2*k)*T(k,u)-(1+u)*A == 4*k*k*(u-F(241,320))**2+F(799,4000000)
        assert 2*T(k,u)-(1+u)*B == (4*b-k)*u+k*u*u
    assert 4*b>k
    stages=[
        (200,250,1120,24,5640),
        (250,300,1010,988,1840),
        (300,350,930,1172,1140),
        (350,400,900,1215,980),
        (400,600,878,1005,1475),
        (600,700,855,-114,3340),
        (700,1000,840,1477,1067)]
    old=[(F(i,20),F(i+1,20),4*b/(1-F(i,20))) for i in range(4)]
    full,partial,cuts,summary=[],[],[],[]
    for l,h,c,e,d in stages:
        l,h=F(l,1000),F(h,1000)
        c,e,d=F(c,10000),F(e,10000),F(d,10000)
        lam=lambda u:e+d*u
        assert old[-1][1]==l<h<=1
        assert all(0<lam(u)<mass(u)/2 for u in (l,h))
        assert d<1
        check(lambda u:4*lam(u)*T(c,u)-mass(u)*(lam(u)+4*b+c*u)**2,l,h,partial,cuts)
        before=len(full)
        for a,z,j in old+[(l,F(1),k)]:
            # Positive quadratic in v. Clip to the entire old interval.
            v=lambda u:max(a,min(z,(u-lam(u)-4*b)/(1+2*j)))
            assert j>0 and a<z
            breaks={(t*(1+2*j)+e+4*b)/(1-d) for t in (a,z)}
            pts=sorted({l,h}|{x for x in breaks if l<x<h})
            for x,y in zip(pts,pts[1:]):
                def f(u):
                    t=v(u)
                    return mass(u)*((u-t)**2/2-lam(u)*(u-t)+T(j,t)-T(c,u))+2*lam(u)*T(c,u)
                check(f,x,y,full,cuts)
        old.append((l,h,c))
        summary.append({"interval":(l,h),"pieces":len(full)-before})
    assert len(full)==75 and len(partial)==7 and len(old)==11
    x,y=F(7,10),F(35497,44665)
    assert cuts==[(x,y),((x+y)/2,y)]
    gamma=F(4,27)
    # Interpolate each branch after multiplying by its positive denominator.
    comparisons=[]
    def num(u): return 4*b+(j-gamma)*u if first else 2*b+j*u
    def den(u): return F(1) if first else 1+u
    for a,z,j in old:
        assert j>=F(21,250) and j*(1+a/7)>=4*b
        for first,l,h in ((True,a,min(z,F(1,2))),(False,max(F(1,2),a),z)):
            if h<=l:
                continue
            check(lambda u:num(u)-F(59,1000)*den(u),l,h,comparisons,cuts)
            check(lambda u:num(u)*(1+F(11,10)*u)-4*b*den(u),l,h,comparisons,cuts)
    assert len(comparisons)==24 and len(cuts)==2
    for first,l,h in [(True,F(0),F(1,2)),(False,F(1,2),F(1))]:
        j=F(21,250)
        check(lambda u:num(u)-F(117,2000)*den(u),l,h,comparisons,cuts)
    assert len(comparisons)==26 and len(cuts)==2
    assert 4*b+(k-gamma)*F(13,50)==F(37,500)+F(19,67500)
    assert [2*b+(4*b-F(59,200))*u+F(37,500)*u*u for u in (F(13,50),F(1))]==[
        F(-1111,625000),F(-83,1000)]
    assert 2*b+(4*b-F(3197,10000))/5==F(23,50000)
    return dict(scalar_scope="L128.Curve.profile_partitions",
                input_table_sha256=digest(stages),
                intervals=summary, extra_splits=cuts,
                partial_removals=len(partial),complete_removals=len(full),
                light_comparisons=len(comparisons),
                minimum_full=min(min(row[2]) for row in full),
                minimum_partial=min(min(row[2]) for row in partial),
                minimum_light=min(min(row[2]) for row in comparisons),
                bernstein_sha256=digest([partial,full,comparisons]))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for this verification.")
    print(json.dumps(audit(),default=str,indent=2))

