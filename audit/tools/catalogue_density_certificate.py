"""Independent power-basis verification of the eight Bernstein boxes for T=23/1000.

The archived program reconstructs Bernstein coefficients by interpolation. Here
both dimensions are assigned affine formal variables on [0,1] and the monomial
expansion is converted directly. Uses only Python's standard rational arithmetic.
"""
from fractions import Fraction as Q
from hashlib import sha256
from math import comb
from pathlib import Path
import json
from catalogue_review_records import INDEX, reference
from census import OUT

class Poly(dict):
    @staticmethod
    def of(k):
        return k if isinstance(k,Poly) else Poly({(0,0):Q(k)})
    def __add__(self,other):
        p=Poly(self)
        for k,b in Poly.of(other).items():
            p[k]=p.get(k,0)+b
        return Poly({k:v for k,v in p.items() if v})
    __radd__=__add__
    def __neg__(self):return Poly({k:-v for k,v in self.items()})
    def __sub__(self,other):return self+-Poly.of(other)
    def __rsub__(self,other):return Poly.of(other)+-self
    def __mul__(self,other):
        p={}
        for (i,j),a in self.items():
            for (k,l),b in Poly.of(other).items():
                ij=(i+k,j+l)
                p[ij]=p.get(ij,0)+a*b
        return Poly({k:v for k,v in p.items() if v})
    __rmul__=__mul__
    def __truediv__(self,v):return self*Q(1,v)
    def __pow__(self,n):
        ans=Poly.of(1)
        for _ in range(n):ans=ans*self
        return ans

def coefficients(lower,upper,pl,pu,branch,index):
    x=Poly.of(lower)+Poly({(1,0):upper-lower})
    p=Poly.of(pl)+Poly({(0,1):pu-pl})
    icap=p*Q(400,1243) if branch=="diluted" else Poly.of(Q(1,25))
    h=Q(1,2)-x; y=1-x; c=p-icap; S=x/2-c; N=x*y-c
    H=(y+h)*S+x*h**2; B=icap/2+h*p; T=Q(23,1000)
    A0=2*T*H-B*S
    U=x*(2*(x*h-c)*(B*S-T*H)+c*T*S)-N**2*h*S/30
    A=(264*x**3*h*S*A0+(48*x*h*S-N**2)*U) if index==1 else A0
    m,n= (10,5) if index==1 else (3,2)
    assert all(i<=m and j<=n for i,j in A)
    return [sum(v*Q(comb(k,i),comb(m,i))*Q(comb(l,j),comb(n,j))
               for (i,j),v in A.items() if i<=k and j<=l)
            for k in range(m+1) for l in range(n+1)]

def build():
    rr=json.loads(INDEX.read_text(encoding="utf-8-sig"))["records"]
    d=next(r for r in rr if r["id"]=="MONCOT-DENSIDAD023")
    refs=[reference(r) for r in d["fuentes"]]; assert all(refs)
    report=Path(refs[0]["path"]); report_text=report.read_text("utf-8-sig")
    assert r"\rho\le13/50\ \Longrightarrow\ \beta<23/1000" in report_text
    assert r"i\le1/25,\ \rho\le7/25\ \Longrightarrow\ \beta<23/1000" in report_text
    original=report.with_name("verificar_reparto_y_densidad.py")
    assert "bernstein_inverse" in original.read_text("utf-8-sig")
    T=Q(23,1000); V=Q(1243,10000); cut=Q(1,25); rate=cut/V
    direct=Q(13,100)
    assert V**2/(8*(V-cut))==T-Q(6071,67440000)
    # A shorter treatment of x<=17/50 by the original neighborhood purchase:
    # s<=1/2-843/3400, G>=41/50+(4/25)^2/s, j<=I.
    small=2*T*(Q(41,50)+Q(4,25)**2/(Q(1,2)-Q(843,3400)))
    assert small>rate*direct>cut and Q(843,10000)>Q(1,16)
    assert Q(2,25)-Q(63,100)**2/(48*Q(1,4))>0
    rows=[]
    for left,right,index,minimum in [
        (340,370,0,Q(1,100000)),(370,392,1,Q(3,10**7)),
        (392,401,1,Q(1,10**7)),(401,420,1,Q(1,10**7)),
        (420,500,0,Q(6,10**6)),
        (340,380,0,Q(207,62500000)),(380,390,0,Q(281,750000000)),
        (390,500,0,Q(237,500000000))]:
        branch="diluted" if len(rows)<5 else "explicit"
        pl,pu=(V,direct) if branch=="diluted" else (direct,Q(7,50))
        cc=coefficients(Q(left,1000),Q(right,1000),pl,pu,branch,index)
        found=min(cc)
        assert found>=minimum>0 and (branch!="explicit" or found==minimum)
        rows.append(dict(x_per_mille=[left,right],P=[str(pl),str(pu)],cap=branch,
                         polynomial=index,coefficients=len(cc),minimum=str(found),
                         printed_lower_bound=str(minimum),
                         vector_sha256=sha256("\n".join(map(str,cc)).encode()).hexdigest()))
    from density_purchases_receipt import build as physical_purchases
    archived = dict(path=str(original),sha256=sha256(original.read_bytes()).hexdigest())
    proof = physical_purchases(rows, archived)
    return dict(result="verified",bounded_scope=d["enunciado"],
       hypotheses=d["hipotesis"],raw_source=refs[0],primary_review=refs[1],
       archived_interpolation_checker=archived,
       independent_check="power basis and monomial-to-Bernstein transform on each rectangle",
       low_x_contradiction_lower_bound=str(small),largest_cap_for_low_x=str(rate*direct),
       low_x_inputs=dict(trace_mass="843/3400",quota_lower="4/25",linear_term="41/50",
            cross_lower="843/10000",xh_upper="1/16",cap_rate=str(rate)),
       external_inputs=["Balogh–Clemen–Lidický, Theorem 2(a,c), with weighted blow-up and continuity"],
       formal_receipt="build/density-purchases-receipt.json",
       formal_endpoints=proof["endpoints"],formal_hypotheses=proof["external_inputs"],
       rational_receipts=rows,lean_status="Complete physical proof of both density windows, including exact kernel identities on all eight Bernstein boxes.")


if __name__=="__main__":
    d=build()
    p=OUT/"build/catalogue-density-certificate.json"
    p.write_text(json.dumps(d,ensure_ascii=False,indent=2)+"\n","utf-8",newline="\n")
    for x in d["rational_receipts"]: print(x["x_per_mille"],x["minimum"])
