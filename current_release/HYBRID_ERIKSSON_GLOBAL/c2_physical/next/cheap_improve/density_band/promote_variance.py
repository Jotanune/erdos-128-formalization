from pathlib import Path
import math,os,json
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="1"
from fractions import Fraction as Q
import joint_rows
p=Path(__file__).parent
rows=[tuple(map(Q,r["dual"])) for r in json.loads((p/"variance_price_bank.json").read_text())]
rows=list(dict.fromkeys(rows))
prices=[]
for x in ["pricesweep_119d5000_1d25_49019d160000.json","joint_bank_477d20000_1d25_49019d160000.json"]:
    prices.extend(tuple(map(Q,ar)) for ar in json.loads((p/x).read_text())["additional_prices"])
prices=list(dict.fromkeys(prices))
def contents(lst):return repr([tuple(map(str,a)) for a in lst])
s1="""from fractions import Fraction as Q
from joint_rows import quad
VROWS=[tuple(map(Q,a)) for a in %s]
PRICES=[tuple(map(Q,a)) for a in %s]

def reduce(K,mu,s,rl,rh,ql,qh,dmax,alpha,top,L,D,old):
    best=old
    for t,b,ell,u in VROWS:
        maxs=None
        topx=t/u
        for high,(jl,jh) in enumerate([(0,qh),(ql,dmax)]):
            for positive,(fl,fh) in enumerate([(0,topx),(topx,dmax)]):
                lo=max(jl,fl);hi=min(jh,fh,dmax)
                if lo>hi:continue
                if positive:A=1-u*alpha;B=top*u+alpha*t;C=-top*t
                else:A=1+u*alpha;B=-alpha*t;C=0
                if high:A-=ell;B+=ell*s
                else:A-=ell*(1+K);B+=ell*2*K;C+=ell*(mu-K)
                B-=b;C+=max(b*rl,b*rh)
                val=quad(A,B,C,lo,hi)
                maxs=val if maxs is None else max(maxs,val)
        best=min(best,t*L-u*(rl-D)/2-rl*rl+maxs)
    return best
"""%(contents(rows),contents(prices))
s2="""from fractions import Fraction as Q
VROWS=[tuple(map(Q,a)) for a in %s]
PRICES=[tuple(map(Q,a)) for a in %s]
def charge(K,U,S,r,q,Y,X,L,D,old):
    best=old
    for t,b,ell,u in VROWS:
        theta=t/u
        upper=[]
        for high in (False,True):
            for positive in (False,True):
                lo=max(Q(0),q.a if high else 0,theta if positive else 0)
                ceil=Q(373,1000)/(2*Y.a)
                hi=min(ceil,ceil if high else q.b,ceil if positive else theta)
                if lo>hi:continue
                def H(z):
                    prop=Q(373,1000)/X.a-(Y/X).a*z if positive else (Y/X).a*z
                    upper_e=S.b*z if high else U.b-K*(1-z)**2
                    return z*z+(u*z-t)*prop+ell*(upper_e-z*z)-b*z+max(b*r.a,b*r.b)
                h0=H(lo);h1=H(hi);top=max(h0,h1)
                if lo<hi:
                    mid=H((lo+hi)/2)
                    c2=2*(h0+h1-2*mid);c1=h1-h0-c2
                    if c2<0 and c1>0 and c1+2*c2<0:top=max(top,h0-c1*c1/(4*c2))
                upper.append(top)
        best=min(best,max(upper)+t*L-u*(r.a-D)/2-r.a**2)
    return best
"""%(contents(rows),contents(prices))
(p/'joint_variance_first.py').write_text(s1);(p/'joint_variance_second.py').write_text(s2)
def copy(base,out,pairs):
    src=(p/base).read_text(encoding="utf-8-sig")
    for a,b in pairs:
        assert a in src,a
        src=src.replace(a,b)
    (p/out).write_text(src,encoding="utf-8")
copy('joint_rows.py','joint_rows_v12.py',[('def proposals(r):','def proposals(r):\n    from joint_variance_first import PRICES\n    yield from PRICES')])
copy('joint_check.py','joint_check_v12.py',[('def filters(r):','def filters(r):\n    from joint_variance_second import PRICES\n    yield from PRICES')])
copy('gate_v10.py','gate_v12.py',[('import joint_rows','import joint_rows_v12 as joint_rows\nimport joint_variance_first as vp'),
('def calc(T,I,hi,a,b,f,g,il=0,rho_lo=0):','def calc(T,I,hi,a,b,f,g,il=0,rho_lo=0,v_cap=None):'),
('    V=best;m=','    V=best if v_cap is None else min(best,v_cap);m='),
('    return dict(gap=flo-up','    if flo<=up and v_cap is None:\n        nv=vp.reduce(K,mh,rh+sh,rl,rh,ql,qh,delta/(2*yl),yl/b,delta/a,L,dd,V)\n        if nv<0:return None\n        if nv<V:return calc(T,I,hi,a,b,f,g,il,rho_lo,nv)\n    return dict(gap=flo-up')])
copy('check_v10.py','check_v12.py',[('import joint_check','import joint_check_v12 as joint_check\nimport joint_variance_second as vp'),
('def bounds(T,I,hi,X,F,il=0,rho_lo=0):','def bounds(T,I,hi,X,F,il=0,rho_lo=0,v_cap=None):'),
('    if V is None:return False','    if V is None:return False\n    if v_cap is not None:V=min(V,v_cap)'),
('    return i0-upper','    if i0<=upper and v_cap is None:\n        nv=vp.charge(K,mu,r+sig,r,q,Y,X,L,D,V)\n        if nv<0:return None\n        if nv<V:return bounds(T,I,hi,X,F,il,rho_lo,nv)\n    return i0-upper')])
copy('verify_v10.py','verify_v12.py',[('gate_v10','gate_v12'),('check_v10','check_v12'),('verify_v10','verify_v12'),('v10_bound','v12_bound'),
 ('files=[here/', 'files=[here/"joint_check_v12.py",here/"joint_rows_v12.py",here/"joint_variance_first.py",here/"joint_variance_second.py",here/')])
copy('scan_v10.py','scan_v12.py',[('gate_v10','gate_v12')])

