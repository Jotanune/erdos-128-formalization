from fractions import Fraction as Q
def filters(r):
    # Labels of admissible multiplier triples; acceptance checks the quadratic with interpolation.
    yield (Q(25563,125000),-Q(265441,500000),Q(2361769,500000))
    yield Q(51,250),-Q(1,2),Q(9,2)
    for ell,off,h in [(4,-3,1),(5,-1,1),(5,-4,0),(6,3,2),(3,-5,1),(7,5,0),(4,-4,2)]:
        yield r+Q(h,250),Q(9,20)+Q(off,100)-ell*r,Q(ell)
def below(l,h,F,cap):
    if l>h:return True
    z0=F(l);z1=F(h)
    if max(z0,z1)>=cap:return False
    if l==h:return True
    zm=F((l+h)/2);lin=4*zm-3*z0-z1;cur=2*(z0+z1-2*zm)
    if cur>=0 or lin<=0 or lin+2*cur>=0:return True
    return lin*lin<4*(-cur)*(cap-z0)
def rejects(K,U,S,R,q,Y,X,L,D,delta,csite):
    maxi=delta/(2*Y.a)
    from anchored_prices import bank
    for t,b,ell in bank:
        cap=(R.a-D)/2-t*L
        def term(high,positive,z):
            purchased=S.b*z if high else U.b-K*(1-z)**2
            # The root-slope has a fixed sign within a piece, so the extremal W endpoint is physical.
            cov=delta/X.a-Y.a/X.b*z if positive else Y.a/X.b*z
            if high and positive:cov=1-csite
            return (z-t)*cov+ell*(purchased-z*z)-b*z+max(b*R.a,b*R.b)
        valid=True
        for high in (False,True):
            for positive in (False,True):
                l=max(Q(0),q.a if high else 0,t if positive else 0)
                h=min(maxi,maxi if high else q.b,maxi if positive else t)
                if not below(l,h,lambda z:term(high,positive,z),cap):
                    valid=False;break
            if not valid:break
        if valid:return True
    return False

