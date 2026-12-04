"""A deterministic polytope of physical four-sample prices, extended on an iid second quartet."""
import os
for opt in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]='1'
from b4west_audit import *
from scipy.optimize import linprog
from itertools import permutations
from functools import lru_cache
def fin():
    sys.path.insert(0,str(H/'sources/second/verify'));from verify_zero_float import gen_tf_graphs_up_to
    return gen_tf_graphs_up_to(4)[4][1]
def npf(a):return np.array(a,dtype=object)
@lru_cache(None)
def attrs():
    mats=fin();a=[]
    for g in mats:
        p=[]
        for i,j,k,z in permutations(range(4)):
            e=g[i][j];e1=g[i][k];e2=g[i][z];e3=g[j][k];e4=g[j][z];ee=g[k][z]
            f=e1+2*e3;o=e2+2*e4
            p.append((e,ee,e1*e2,e*e1*e2,e1*e*e4,e1*e2*e3*e4,f,o,e1,e2,e3,e4))
        a.append(p)
    return a
def vector(fn):
    return npf([sum((fn(*p) for p in bag),F(0))/24 for bag in attrs()])
def asr(a):return tuple(F(z) for z in a)
def catalog(b,l,h,I):
    rows={};v=lambda key,f: rows.setdefault(key,asr(vector(f)))
    for i in range(7):rows['type'+str(i)]=tuple(F(i==j) for j in range(7))
    rho=vector(lambda e,*r:e);r2=vector(lambda e,ee,*r:e*ee)
    s2=vector(lambda e,ee,z,*r:z);s3=vector(lambda e,ee,z,u,*r:u)
    p4=vector(lambda e,ee,z,u,p,*r:p);c4=vector(lambda e,ee,z,u,p,c,*r:c)
    S=npf([F(z in (1,3,4)) for z in range(7)]);one=npf([F(1)]*7)
    assert np.all(S==6*rho-3*r2-24*s2+12*s3+36*p4-18*c4)
    rows['densitylo']=asr(rho-l);rows['densityhi']=asr(h-rho)
    rows['densitybox']=asr((l+h)*rho-l*h-r2)
    for t in (l,(l+h)/2,h):rows['densitytan'+str(t)]=asr(r2-2*t*rho+t*t)
    from site7_rows import cap_at
    cap=cap_at(b)
    rows['N(v)-cut']=asr(rho/2-s2-I)
    rows['degree_cap']=asr(cap-rho)
    for i in range(13):
        t=F(i,24)
        rows['capquad'+str(t)]=asr(-s3+(cap+2*t)*s2-(2*cap*t+t*t)*rho+cap*t*t)
        rows['positivequad'+str(t)]=asr(s3-2*t*s2+t*t*rho)
        # Nonedges only. E[(1-A)(D-C)^2]=s2-s3-2*tP4+tC4, and E[(1-A)(D-C)]=rho-2s2.
        rows['codsquare'+str(t)]=asr(s2-s3-2*p4+c4-2*t*(rho-2*s2)+t*t*(1-rho))
    co={'var':(-4*b,F(1,2),-F(1,2),0,0,-4*b,4*b)}
    slopes={'C060a':(F(89,250),F(3557,100000)),'C060b':(F(161,250),F(7559,100000))}
    for z in get(H.parent/'nexus_region4/cycle_086/slopes.json'):
        if not z['quiet']:slopes[z['id']]=F(z['m']),F(z['n'])
    for k,(m,n) in slopes.items():co[k]=(-4*b,F(1,2),-F(1,2),-m/2,n,0,0)
    for role,aa,d in [('uniform',F(2,47),F(0)),('random',F(0),F(1,4)),('diluted',F(443,12275),F(12,491)),('right',F(49741,943525),-F(1200,37741))]:
        co[role]=(-2*I,F(1,2),-F(1,2),-F(1,2)+2*d,2*aa,0,0)
    def term(c,e,ee,z,u,p,k,f,o,*rest):
        cross={f,o}=={1,2};rr=(f==o==0);same=(f==o and f!=0)
        return e*sum(a*v for a,v in zip(c,[1,ee,ee*cross,ee*rr,rr,same,cross]))
    for k,c in co.items():rows['edge'+k]=asr(vector(lambda *p:term(c,*p)))
    packets=attrs();base=np.array([[[r[s] for s in [0,1,6,7]] for r in ps] for ps in packets])
    for edge_root in (0,1):
        for m in range(1,8):
            policy=np.array([1 if (m>>j)&1 else -1 for j in range(4)])
            eg,ez,sg,sh=(base[:,:,j] for j in range(4));root=(eg==edge_root);pair=policy[sg]*policy[sh]
            mass=npf([F(int(v),24) for v in root.sum(1)])
            quad=npf([F(int(v),24) for v in (root*pair).sum(1)])
            bill=npf([F(int(v),96) for v in (root*ez*(1+pair)).sum(1)])
            suf=f'{edge_root}_{m}'
            rows['cut'+suf]=asr(bill-I*mass)
            for ell in (F(1,12),F(1,8),F(1,4),F(1,2),F(1)):
                risk=h/2-4*b
                rows['HC'+suf+'_'+str(ell)]=asr(bill+mass*(risk*ell/2-2*b)+quad*(risk/(2*ell)-2*b))
    return rows,S
def opt(rows,sg,S):
    names=list(rows);A=np.array([rows[k] for k in names],dtype=object)
    sol=linprog(-sg*S.astype(float),A_ub=-A.astype(float),b_ub=np.zeros(len(A)),A_eq=np.ones((1,7)),b_eq=[1],bounds=(0,None),method='highs',options={'threads':1})
    assert sol.success
    # Obtain exact bound by rounding nonnegative duals. For all physical p, sg*m <= max_i(sg*S_i + sum lambda A_i).
    lam=[max(F(0),F.from_float(-float(x)).limit_denominator(10**8)) for x in sol.ineqlin.marginals]
    bound=sg*S.copy();weights=[]
    for x,k,c in zip(lam,names,A):
        if x:bound+=x*c;weights.append([k,str(x)])
    return max(bound),weights
def go():
    cases=get(HERE/'site7_prices.json');joint0=joint();results={}
    for tag,rec in cases.items():
        raw=np.load(HERE/rec['snapshot'])['primal'];p=npf([max(F(0),F.from_float(float(z))) for z in raw]);J=(p@joint0.reshape(410,49).astype(object)).reshape(7,7)/(70*sum(p));assert sum(J.ravel())==1
        l,h=map(lambda z:F(z.replace('d','/')),tag.split('_')[-2:])
        out={}
        for b in (F(477,20000),F(19,800)):
            if b==F(477,20000):I=F(799,20000) if tag.startswith('p9west') else F(1997,50000) if h<=F(49019,160000) else F(7949,200000)
            else:I=F(3947,100000) if h<=F(3197,10000) else F(196871,5000000)
            rows,S=catalog(b,l,h,I);u,wu=opt(rows,1,S);neg,wl=opt(rows,-1,S);low=-neg
            rows['proved_S_lower']=asr(S-low);rows['proved_S_upper']=asr(u-S)
            prices={}
            for name,g in rows.items():
                for label,m in [('S',S),('complement',1-S),('both_lower',S-low),('both_upper',u-S)]:
                    z=sum(m*(J@npf(g)))
                    prices[label+'|'+name]=z
            selected=sorted(prices,key=prices.get);n=sum(z<0 for z in prices.values())
            out[str(b)]=dict(I=I,lower=low,upper=u,true_m=sum(S*J.sum(1)),low_dual=wl,high_dual=wu,range_rows=len(rows),separators=n,best=[[k,prices[k]] for k in selected[:5]],covariance=sum(S*(J@S))-sum(S*J.sum(1))**2)
            print(tag,str(b),float(low),float(u),n,[(k,float(prices[k])) for k in selected[:2]],flush=True)
        results[tag]=out;emit('b4west_separation.json',results)
if __name__=='__main__':go()

