from common import *
import hashlib
def renormalize(path,doc,b):
    mu={k:F(v) for k,v in zip(doc["family"],doc["multipliers"])}
    src=rd("coeff_input_original.json");r=F(10**10,src["denom"])
    def scale(v,fac):
        if isinstance(v,list):return [scale(i,fac) for i in v]
        return round(int(v)*fac)
    def sqfac(k):return F(math.isqrt(mu[k].numerator*10**32//mu[k].denominator),10**16)*r
    for sb in src["sos_blocks"]:
        fam=sb["label"][1];sb["V_int"]=scale(sb["V_int"],sqfac(fam))
    for label,fam in (("alpha_rho_int","edge"),("k1_ex_lin_int","k1"),("ne_v6_lin_int","k2v"),("v8_2k2_a_int","v4"),("v8_2k2_b_int","v4")):
        src[label]=scale(src[label],mu[fam]*r**2)
    for label,fam in (("k2_sos_V_int","k2v"),("ne_v4_sos_V_int","k2v"),("she_sos_V_int","k2v"),("ne_v6_sos_V_int","k2v"),("v9_2k2_sos_V_int","v4")):src[label]=scale(src[label],sqfac(fam))
    for lab in ("e2_lin_terms","e2_sos_terms","e2q_terms","t3_terms","t4_terms"):
        fam=lab[:2]
        for nt in src[lab]:
            if "y_int" in nt:nt["y_int"]=scale(nt["y_int"],mu[fam]*r**2)
            else:nt["V_int"]=scale(nt["V_int"],sqfac(fam))
    src["denom"]=10**10;src["beta_num"]=b.numerator;src["beta_den"]=b.denominator
    src["description"]="Integer sums of squares and nonnegative scalar coefficients. Derived from Eriksson (MIT), with 11 reoptimized family weights."
    for k in ("verified_margin","exact_margin","maxL","target_desc","threshold","desc"):src.pop(k,None)
    path.write_text(json.dumps(src,separators=(",",":")),encoding="utf-8")
def verify_cert(b):
    base="global_reweight_"+str(b.numerator)+"_"+str(b.denominator);path=D/("cert_"+str(b.numerator)+"_"+str(b.denominator)+".json")
    renormalize(path,rd(base+"_original.json"),b)
    start=time.monotonic();erik.ast_audit_self();cols,_,_=erik.verify_n8(str(path),return_L=True)
    hh=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    write(base+"_receipt.json",dict(beta=str(b),maximum=str(max(cols)),decimal=float(max(cols)),negative=sum(x<0 for x in cols),minimum=str(min(cols)),worst=int(cols.index(max(cols))),seconds=time.monotonic()-start,cert_bytes=path.stat().st_size,cert_sha256=hh(path),verifier_sha256=hh(Path(erik.__file__)),columns=list(map(str,cols))))
if __name__=="__main__":verify_cert(F(sys.argv[1]))
