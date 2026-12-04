"""Reconstruct strict direct-moment tests on the uniform rational threshold band."""
from collections import Counter
from fractions import Fraction as F
from forest_supplemental_neighbours import remaining_boxes
from forest_guard_boxes import I,T,psi
from forest_neighbour_boxes import Span

LOW = T-F(1,2**40)
ALPHA=F(3673,10000)

def fields(box):
    (xl,xh),(zl,zh),(il,ih),(ll,lh)=box
    sT=Span(LOW,T)
    x=Span(xl,xh);y=1-x;y2=Span(y.lo**2,y.hi**2);xy=Span(xl*(1-xl),xh*(1-xh))
    p=F(1,2)/y;q=1-p;h=x/y
    jl,ju=4*LOW*y2.lo,4*T*y2.hi
    sl,su=min(I,I+psi(xh)-T),min(I,I+psi(xl)-LOW)
    j=Span(min((1-z)*jl+z*sl for z in (zl,zh)),max((1-z)*ju+z*su for z in (zl,zh)))
    mu=j/y2
    if mu.hi<4*LOW:return None
    mu=Span(max(mu.lo,4*LOW),mu.hi);r=2*mu
    s=(j-sT)/(y2*q)
    sig1=(j*(1-2*q)-sT)/(y2*q)
    sig2=(mu*(1-2*q)-sT/y2)/q
    sigma=min(sig1.hi,sig2.hi)
    tc=(sT-ih+j)/(y2*q);delta=h/2-tc
    cost=max(il,LOW+j.lo-psi(xl));ceiling=min(F(3197,20000),ih+xy.hi*lh)
    degree=ALPHA/2/y.lo
    slope=min(((h*Span(ll,lh)+(j-sT)/y2-tc)/p).hi,
              (((ceiling-ih)/y2+mu-tc-4*sT*p*p)/p).hi)
    return locals()

def certify(box):
    data=fields(box)
    if data is None:return "empty",None
    r,q,h,s,p,tc,delta,sigma,slope,degree,mu,j,xy,y,x,ceil,cost,ll,lh,ih=[data[k] for k in
        ('r','q','h','s','p','tc','delta','sigma','slope','degree','mu','j','xy','y','x','ceiling','cost','ll','lh','ih')]
    a=4*(r-q).lo-(s-8*Span(LOW,T)*p).hi
    b=(r*Span(sigma)).hi if sigma>=0 else r.lo*sigma
    # r*(s-r) <= r*sigma; the interval for the upper factor is a point.
    lo=max(0,q.lo-r.hi);hi=q.hi
    if q.hi<=degree:hi=min(hi,q.hi*max(0,1-r.lo/degree))
    if hi<lo:return "range",(lo,hi)
    curvature=4+4*LOW
    vertex=max(lo,min(hi,-a/(2*curvature)))
    if curvature*vertex**2+a*vertex>b:return "quadratic",(lo,hi,a,b)
    l,u=vertex,hi
    for _ in range(24):
        n=(l+u)/2
        if curvature*n*n+a*n>b:u=n
        else:l=n
    star=max(lo,min(u,slope/(8*LOW)))
    bill=(r*delta).hi+slope*star-4*LOW*star**2
    if bill<0:return "negative",(lo,u,a,b,bill)
    residual=bill/h.lo
    positive=mu.hi*max(0,delta.hi)+max(0,slope)*u
    bias=min(F(1),(4*positive/h.lo+2*residual)/r.lo)
    if s.lo<=0 or 6*residual>=r.lo or 2*residual>=degree:return None,None
    rest=max(1-ALPHA/y.lo,r.lo/(2*s.hi))
    cap=ALPHA*x.hi/2;A=max(0,ih-j.lo);cross=min(ceil-cost,xy.hi*lh)
    price=max(0,ceil-4*LOW)
    cells=96
    for i in range(cells):
        a0,a1=residual*i/cells,residual*(i+1)/cells
        M=min(F(1),max(F(0),1-2*ll+2*max(0,sigma)/s.lo))
        if rest>q.hi:
            t=sigma-2*(1-q.hi/rest)*a0
            tip=t/(s.lo if t>=0 else s.hi)
            if tip<2*ll-1:continue
            M=min(M,max(F(0),1-2*ll+2*max(0,tip)))
        pure=2*(r.lo-2*a1-4*residual)**2/(r.hi*(1-2*a0/degree))
        bx=max(0,cap*residual+min(0,2*A-cap)*a0)
        saving=pure-M*bias
        c=bx/r.lo+y.hi**2*residual+cross/2-(xy.lo*max(0,saving)+xy.hi*min(0,saving))/4
        skew=min(1,y.hi*M+x.hi*bias,price/(4*LOW))
        if c>=cost and c+price*skew-2*LOW*skew**2>=2*LOW:return None,None
    return "panel",(residual,bias)

def pilot():
    results=Counter()
    for pos,(event,label,box) in enumerate(r for r in remaining_boxes() if r[1]=="momentos_directos"):
        if pos%256:continue
        reason,_=certify(box)
        results[reason]+=1
    print(results,flush=True)

if __name__=="__main__":
    pilot()
