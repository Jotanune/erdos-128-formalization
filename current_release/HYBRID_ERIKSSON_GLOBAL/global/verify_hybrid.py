"""Exact verifier for optional strengthened binary bipartite UPT rows; original enumeration is MIT Eriksson."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
import ast,sys,time,json,hashlib,inspect,math
from pathlib import Path
from fractions import Fraction as F
HERE=Path(__file__).resolve().parent
SRC=HERE.parent/"sources"/"second"/"verify"
sys.path.insert(0,str(SRC))
import verify_zero_float as core
from functools import lru_cache

@lru_cache(None)
def certified_theta(theta,b,d,k,l):
    cap=F(1,2);r=cap-8*b;w=F(1,2)-d
    assert b>0 and r>0 and l>0 and k>=0 and abs(d)+k<=F(1,2) and 0<=theta<=1
    # Power basis of the sufficient negative-imbalance quartic from the independent UPT proof.
    c=[theta*r*l*l,theta*r*(2*l-l*l)-4*l*r,
       theta*r*(1-2*l)+4*l*r+8*l*b*w,-theta*r+8*l*b*(w+k),8*l*b*k]
    v=[sum(F(math.comb(i,j),math.comb(4,j))*c[j] for j in range(i+1)) for i in range(5)]
    def test(row,depth):
        if min(row)>=0:return 1
        assert depth>0 and row[0]>=0 and row[-1]>=0
        table=[row]
        while len(table[-1])>1:
            u=table[-1];table.append([(s+t)/2 for s,t in zip(u,u[1:])])
        return test([u[0] for u in table],depth-1)+test([u[-1] for u in reversed(table)],depth-1)
    return test(v,16)

def coefficients(term,b,d,k,l,is_bip=False):
    if "theta" not in term:return core.up_coeffs_exact(b,d,k,l,is_bip)
    assert is_bip
    theta=F(*term["theta"]);certified_theta(theta,b,d,k,l)
    a0=theta*l/2;a1=1-theta;a2=theta/(2*l)
    return (F(1,2)-d,F(1,2)+d,a0/2,-4*b*a0-2*b,-4*b*a1,-4*b*a2-2*b,k,-k+a2/2,-d+a1/2)

def run(cert_file):
    # The only change to the original kernel is dispatching the four UPT calls to the selected exact coefficient function.
    # No enumeration, exact-sign assertion or aggregate is suppressed.
    src=inspect.getsource(core.verify_n8);old="cs = up_coeffs_exact(beta, delta, kap, lam, is_bip=";new="cs = coefficients(nt, beta, delta, kap, lam, is_bip="
    assert src.count(old)==4
    src=src.replace(old,new);ns=dict(vars(core),coefficients=coefficients);exec(compile(src,"hybrid_verifier","exec"),ns)
    cert=json.loads(cert_file.read_bytes())
    for name in ("e2_lin_terms","e2_sos_terms","t3_terms","t4_terms"):
        for t in cert[name]:
            if "theta" in t:
                assert name.startswith("e2") or cert["rule"+name[1]+"_specs"][t["rule_idx"]]["is_bip"]
    core.ast_audit_self()
    start=time.monotonic();cols,_,_=ns["verify_n8"](str(cert_file),return_L=True)
    hh=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
    b=F(cert["beta_num"],cert["beta_den"]);tag=f"{b.numerator}_{b.denominator}"
    data=dict(beta=str(b),maximum=str(max(cols)),decimal=str(max(cols).numerator*10**14//max(cols).denominator)+"e-14",negative=sum(c<0 for c in cols),minimum=str(min(cols)),worst=cols.index(max(cols)),seconds=time.monotonic()-start,cert_bytes=cert_file.stat().st_size,cert_sha256=hh(cert_file),original_sha256=hh(Path(core.__file__)),verifier_sha256=hh(Path(__file__)),columns=list(map(str,cols)))
    # Wall-clock and human-readable display are outside every arithmetic decision.
    (HERE/f"hybrid_{tag}_receipt.json").write_text(json.dumps(data,indent=1),encoding="utf-8")
    return data
if __name__=="__main__":run(Path(sys.argv[1]))

