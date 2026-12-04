from edge_flags import *
from realizability import vector7
def extra_rows(lo,hi):
    t=T2=F(1,68);rho0=F(3197,10000)
    cap=(rho0-(1-t)**2*lo)/(2*t*(1-t))
    if cap>=F(919,2500):return
    for q in rd("seven_independent.json"):
        v,den=vector7(q,cap)
        yield "IND_TILT_"+str(q["h"]),v,den
    # Complete the square locally on three-site flags? Here condition the C059 and C086 scalar projections
    # on an independent H3 atom. Both estimates hold on the same physical graph.
    vals=arms()
    for (name,tag), (v,den) in vals.items():yield name+"_"+str(tag),v,den
def arms():
    gf=graphs();adj6=gf[3][1];P=P8;target=[]
    for A in adj6:target.append(A[0][1]+2*A[0][2]+4*A[1][2])
    A0=np.zeros((410,3,7),dtype=np.int32)
    for h,adj in enumerate(gf[8][1]):
        A=np.array(adj,dtype=np.int32)
        er=lambda i,j:A[P[i],P[j]]
        code=er(5,6)+2*er(5,7)+4*er(6,7)
        e01=er(0,1);rho=e01;Q=e01*er(2,3)*(1-er(0,2))*(1-er(0,3))*(1-er(1,2))*(1-er(1,3))
        d2=e01*er(0,2);c5=d2*er(1,3)*er(3,4)*er(4,2);p2=e01*er(2,3)
        for j,c in enumerate(target):
            q=code==c
            for k,obs in enumerate((np.ones_like(rho),rho,Q,d2,c5,p2,er(2,3)*d2)):
                A0[h,j,k]=obs[q].sum()
    c0=F(2,47)+F(3,20)*F(151,1000);out={}
    # 2 rho i <= Q + lambda (rho-2 d2) + C5/lambda
    for lam in (F(1,100),F(1,40),F(1,25),F(1,16),F(1,12),F(1,10)):
        cs=[0,lam-2*c0,1,-2*lam,1/lam,F(3,20),0]
        den=math.lcm(*(F(z).denominator for z in cs));vec=A0@np.array([int(F(z)*den) for z in cs],dtype=np.int64)
        for j in range(3):out[f"C59_{lam}",j]=vec[:,j],40320*den
    return out
