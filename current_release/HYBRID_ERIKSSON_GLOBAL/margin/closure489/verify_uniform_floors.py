import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
import json,hashlib
from pathlib import Path
from fractions import Fraction as Q
work=Path(__file__).resolve().parent
def sha(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def vertices(q0,q1,q2,l,h):
    ts=[l,h]
    if q2:
        t=-q1/(2*q2)
        if l<t<h:ts.append(t)
    return [q0+q1*t+q2*t*t for t in ts]
def main():
 inp=json.loads((work/"uniform_floor_numeric.json").read_bytes());records=[]
 for (s,r) in zip(("2397","2390","2375"),inp):
    B,C,M,c=[Q(r[z]) for z in ("B","floor","M","breakpoint")]
    a,m=Q(1,3),Q(3,8)
    assert a<c<m and Q(9,16)*C<B and C/2<B
    ll=M*(1-c)**2-C
    left=vertices(M-C-Q(9,32)+B,-2*M+Q(5,4),M-Q(3,2),c,m)
    right=vertices(M-C+B,-2*M-Q(1,4),M+Q(1,2),m,Q(1,2))
    assert min(ll,*left,*right)>=0
    K=4*B;gap=K-(1+3*K)*M+(3+4*K)*M*M
    assert gap>0 and 1+3*K-2*(3+4*K)*M>=0
    def price(x):return x*(C+(3*x*x/2-5*x/4+Q(9,32) if x<=m else x*(Q(1,2)-x)/2))
    assert price(a)<B and price(m)<B and 9*a-Q(5,2)>0
    quad=vertices(B-Q(2,5)*(C+Q(1,50)),Q(1,25)-C,Q(27,80),m-Q(2,5),Q(1,10))
    assert min(quad)>0
    records.append(dict(b=str(B),floor=str(C),infimum_discriminant_gap=str(gap/(1+K)),min_scalar_price_margin=str(min(B-price(a),B-price(m),*quad))))
 x=Q(2,5);b=Q(19,800);i=Q(3939,100000);j=Q(3563,100000);psi=x*(Q(1,2)-x)/2
 assert i<Q(394,10000) and 4*b*(1-x)**2<=j and b*(1-x)<=x*j and j<=i+psi-b
 mods=["AllCutFloor","Floor2397","Floor2390","Floor2375"]
 files={"UNIFORM_CUT_FLOORS.md","generate_floor_instances.py","verify_uniform_floors.py","uniform_floor_numeric.json"}
 for m in mods:
    files.update(m+x for x in (".lean",".olean",".log"));line=(work/(m+".log")).read_text("utf8")
    assert "error" not in line and "sorryAx" not in line and "[propext, Classical.choice, Quot.sound]" in line
 receipt=dict(universal_cut_floor=records,scope="All finite triangle-free simple graphs, all nonnegative real weights summing to one, every actual cut; no density or externally assumed theorem.",independent_scalar_witness=dict(x="2/5",i=str(i),j=str(j),B=str(b)),files={z:sha(work/z) for z in sorted(files)})
 f=work/"uniform_floor_FREEZE.json";data=(json.dumps(receipt,indent=2)+"\n").encode()
 if f.exists():assert data==f.read_bytes()
 else:f.write_bytes(data)
 print(sha(f))
if __name__=="__main__":main()
