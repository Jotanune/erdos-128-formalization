"""Three-coordinate degree certificates with a jointly enclosed physical energy."""
from fractions import Fraction as F
from functools import lru_cache
from forest_correlated_panels import jets
from forest_joint_panels import fields,LOW,T,ALPHA,I,down,up
from forest_shared_search import pack,bound
from forest_joint_energy_correlated import strong

def candidate(region,event,depth=15,axes=(0,1,2)):
    if region[0][0]<F(3,8):return
    data=fields(region)
    if not data:return
    J,H=map(F,event["ceilings"])
    panel=strong(region,J,H)
    if not panel:return
    box,make=jets()
    ranges=(*[box(*region[k]) for k in (0,1,3)],box(LOW,T),box(*region[2]))
    radii=[(ranges[k].hi-ranges[k].lo)/2 for k in axes]
    cls=make(radii)
    def coord(k):return cls.variable(ranges[k],axes.index(k)) if k in axes else cls(ranges[k])
    def co(a):return cls(box(a))
    x,z,L,τ,cost=map(coord,range(5))
    y=1-x;p=1/(2*y);q=1-p;h=x/y
    j=(1-z)*4*τ*y**2+z*(I+x*(F(1,2)-x)/2-τ)
    r=2*(j/y**2);fixed=event.get("upper_price",False)
    cap=co(region[2][1]) if fixed else cost
    k=4*τ;s=(r/2-k*(p*p))/q
    t=((τ-cap+(y*y)*(r/2))/(y*y))/q
    C=(h*L+r/2-t-k*(p*p))/p
    α=ALPHA/y
    qbox,hbox=data["q"],data["h"];alpha_top=ALPHA/data["y"].lo;top=alpha_top/2
    zero=co(0);one=co(1);half=co(F(1,2))
    choices={"one":(one,zero),"capacity":(α/h,-1/h),"flip":(zero,1/h),"lowerHalf":(half,zero),"upperHalf":(half,zero)}
    def row(coeff,obs):
        B,K,a,e,N=map(F,coeff)
        U=(J-r*(F(1,2)-L) if obs==0 else r*H)-B*(r*(s-r))-K*(r/2)
        slopeZ=B*(s-2*k*p)+N*C;curv=(B+N)*k
        base0=-a*r-B*(r*r)-e*L;part0=(-r*L if obs==0 else zero)
        base1=a+2*B*r-N*t
        @lru_cache(maxsize=None)
        def polynomial(piece,zlo,zhi,high):
            z,z1=(q,F(-1)) if piece=="low" else (zero,F(0)) if piece=="high" else (cls(box(zlo,zhi)),F(0))
            f0=base0+slopeZ*z-curv*(z*z)+part0-U
            fa=-B-curv*(z1*z1)
            g=(C*z-k*(z*z),h-t+C*z1-2*k*z*z1,-k*(z1*z1))
            sign=1 if high else -1
            fb=base1+slopeZ*z1-2*curv*z*z1+(L if obs==0 else -sign)-(K if high else 0)
            c,b=(e+r,N*h-1) if obs==0 else (co(e),N*h+2*sign)
            @lru_cache(maxsize=None)
            def value(name):
                if name=="mixed":cs=(f0,fb,fa)
                elif name=="tail":cs=(c*g[0],h*f0+b*g[0]+c*g[1],h*fb+b*g[1]+c*g[2],h*fa+b*g[2])
                else:
                    ec,eb=choices[name];cs=(f0+c*ec,fb+c*eb+b*ec,fa+b*eb)
                return pack(cs,radii)
            return c,b,value
        def probe(lo,hi,piece):
            zl=zh=F(0)
            if piece=="crossing":zl=max(0,qbox.lo-hi);zh=max(0,qbox.hi-lo)
            branches=[]
            for high in (False,True):
                low=max(F(1,2) if high else 0,lo/hbox.hi)
                highW=min(1 if high else F(1,2),max(0,alpha_top-lo)/hbox.lo)
                if low>highW:branches.append("vacant");continue
                c,b,v=polynomial(piece,zl,zh,high)
                lower=min(c.lo+b.lo*lo,c.lo+b.lo*hi); upper=max(c.hi+b.hi*lo,c.hi+b.hi*hi)
                names=[]
                if lower>=0:
                    names=["one","capacity"]+([] if high else ["lowerHalf"])+(["tail"] if lo>0 else [])
                elif upper<=0:names=["flip"]+(["upperHalf"] if high else [])
                for name in names:
                    if bound(v(name),lo,hi)<=0:branches.append(name);break
                else:
                    a0,b0,fc=down(lower),up(upper),up(bound(v("mixed"),lo,hi))
                    if fc+max(a0*low,a0*highW,b0*low,b0*highW)>0:return
                    branches.append(["mixed",a0,b0,fc])
            return [hi,piece,*branches]
        def split(l,u,p,d):
            good=probe(l,u,p)
            if good:return [good]
            if d:
                m=(l+u)/2;a=split(l,m,p,d-1)
                if a:
                    b=split(m,u,p,d-1)
                    if b:return a+b
        result=[]
        for l,u,part in ((F(0),min(top,qbox.lo),"low"),(max(0,qbox.lo),min(top,qbox.hi),"crossing"),(max(0,qbox.hi),top,"high")):
            if l>=u:continue
            chunk=split(l,u,part,depth)
            if not chunk:return
            result+=chunk
        return result
    grids=[]
    for o,w in enumerate(event["coefficients"]):
        g=row(w,o)
        if not g:return
        grids.append(g)
    return dict(region=region,coefficients=event["coefficients"],fixed=fixed,energy=panel,grids=grids,axes=list(axes))
