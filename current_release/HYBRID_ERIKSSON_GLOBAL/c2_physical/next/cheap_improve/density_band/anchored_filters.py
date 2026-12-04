from fractions import Fraction as Q
def quad(A,B,C,l,h):
    if l>h:return None
    vals=[(A*l+B)*l+C,(A*h+B)*h+C]
    if A<0 and l<-B/(2*A)<h: vals.append(C-B*B/(4*A))
    return max(vals)
def exclude(K,mu,s,r0,r1,ql,qh,dmax,alpha,top,L,D,t,b,lam,csite):
    ceiling=(r0-D)/2-t*L
    for side,(l,h) in enumerate([(Q(0),min(t,dmax)),(max(Q(0),t),dmax)]):
        for low,(dl,dh) in enumerate([(Q(0),qh),(ql,dmax)]):
            l1=max(l,dl);h1=min(h,dh)
            if l1>h1:continue
            if side==0:A,B,C=alpha,-alpha*t,Q(0)
            else:A,B,C=-alpha,top+alpha*t,-top*t
            if low==1 and side==1:A=0;B=1-csite;C=-(1-csite)*t
            if low==0:A-=lam*(1+K);B+=2*K*lam;C+=lam*(mu-K)
            else:A-=lam;B+=lam*s
            B-=b;C+=max(b*r0,b*r1)
            if quad(A,B,C,l1,h1)>=ceiling:return False
    return True
def proposals(r):
    yield Q(25563,125000),-Q(265441,500000),Q(2361769,500000)
    yield Q(51,250),-Q(1,2),Q(9,2)
    for ell,off,h in [(4,-3,1),(5,-1,1),(5,-4,0),(6,3,2),(3,-5,1),(7,5,0),(4,-4,2)]:
        yield r+Q(h,250),Q(9,20)+Q(off,100)-ell*r,Q(ell)
def wins(K,mu,s,r0,r1,ql,qh,dmax,alpha,top,L,D,csite):
    from anchored_prices import bank
    r=(r0+r1)/2
    return any(exclude(K,mu,s,r0,r1,ql,qh,dmax,alpha,top,L,D,t,b,l,csite) for t,b,l in bank)

