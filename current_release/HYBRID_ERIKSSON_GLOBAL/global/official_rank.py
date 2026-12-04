from global_sdp import *
from collections import defaultdict
import hashlib
def ds(q):return [q.numerator,q.denominator]
def export(b,cfg="A"):
    cert=rd("coeff_input_original.json");G=10**14
    cert={k:cert[k] for k in ("N","scale","rule3_specs","rule4_specs")}
    cert.update(denom=G,beta_num=b.numerator,beta_den=b.denominator,description="Order eight with fixed Eriksson rules. Rational nonnegative multipliers and integer Gram factors optimized independently.")
    for key in ("k2_sos_V_int","ne_v4_sos_V_int","she_sos_V_int","ne_v6_sos_V_int","v9_2k2_sos_V_int","sos_blocks","e2_lin_terms","e2_sos_terms","t3_terms","t4_terms","e2q_terms"):cert[key]=[]
    cert["alpha_rho_int"]=0;cert["k1_ex_lin_int"]=[0]*12;cert["ne_v6_lin_int"]=[0]*15;cert["v8_2k2_a_int"]=0;cert["v8_2k2_b_int"]=0
    dks=[(F(0),F(0)),(F(0),F(1,2)),(F(1,2),F(0)),(F(-1,2),F(0))]
    e2l=list(map(F,("1/100","1/40","1/20","1/12","1/8","1/5","3/10","1/2","4/5")))
    ls34=list(map(F,("1/50","1/25","3/50","2/25","1/10","13/100","17/100","11/50","3/10","9/20")))
    qs=list(map(F,("1/25","2/25","7/50","11/50","7/20","11/20")))
    lut={}
    for lam,dk,bip in itertools.product(set(e2l+ls34),dks,[True,False]):
        de,k=dk;co=ucoeff(b,de,k,lam,"mantel" if bip else None);lut[tuple(co),bip]=(lam,de,k)
    if cfg!="A":
        for lam,(de,k) in itertools.product(set(e2l+ls34),dks):
            co=ucoeff(b,de,k,lam,F(1,2))
            lut.setdefault((tuple(co),True),(lam,de,k))
    for t,(de,k) in itertools.product(qs,dks):
        q0=t*(1+2*t)/(2*(1+t)**2);q2=(1+2*t+3*t*t)/(2*t*(1+t)**2);q4=-1/(2*t*(1+t)**2);a=F(1,2)+de
        co=[-4*b*q0-2*b,-4*b*q2-2*b,-4*b*q4,q0/2,q2/2-k,q4/2,1-a,a,k,-de]
        lut[tuple(co),True]=(t,de,k)
    sos=defaultdict(list);terms={}
    n0="master_"+cfg+"_"+str(b.numerator)+"_"+str(b.denominator)
    phys={"edgebase":"k2_sos_V_int","nebase":"ne_v4_sos_V_int","edgesh":"she_sos_V_int","nesh":"ne_v6_sos_V_int","v9":"v9_2k2_sos_V_int","k1":"k1_ex_lin_int","v6":"ne_v6_lin_int","v8a":"v8_2k2_a_int","v8b":"v8_2k2_b_int"}
    factor=lambda v,mu:round(F(v)*math.isqrt(mu.numerator*10**68//mu.denominator)*G/10**34)
    for r in rd(n0+"_rules.json"):
        key=r["family"];co=tuple(map(F,r["coeff"]));mu=F(r["weight"]);a=r.get("index")
        if key.startswith("gram_"):
            lab="t"+key.split("_",1)[1]
            for v in r["V"]:sos[lab].append([factor(z,mu) for z in v])
        elif key=="lower_density":cert["alpha_rho_int"]+=round(mu*G*G)
        elif key in phys:
            label=phys[key];mu*=4
            if r["kind"]=="S":
                for v in r["V"]:cert[label].append([factor(z,mu) for z in v])
            elif isinstance(cert[label],list):cert[label][a]+=round(mu*G*G)
            else:cert[label]+=round(mu*G*G)
        else:
            group="e2_sos_terms" if key=="e2sos" else "e2_lin_terms" if key=="e2lin" else "e2q_terms" if key=="quartic" else key.split("_")[0]+"_terms"
            assert group in cert,(key,group)
            rule=int(key.split("_")[1]) if key.startswith(("t3_","t4_")) else None
            bip=True if rule is None else bool(cert["rule"+key[1]+"_specs"][rule]["is_bip"])
            lam,de,k=lut[co,bip]
            corrected=bool(bip and key!="quartic" and tuple(ucoeff(b,de,k,lam,"mantel"))!=co)
            idx=(group,rule,lam,de,k,corrected)
            if idx not in terms:
                obj={"t" if key=="quartic" else "lam":ds(lam),"delta":ds(de),"kap":ds(k)}
                if rule is not None:obj["rule_idx"]=rule
                if corrected:obj["theta"]=ds(strengthened_theta(b,de,k,lam,F(1,2)))
                if group=="e2_sos_terms":obj["V_int"]=[]
                else:obj["y_int"]=[0]*15 if key=="e2lin" else [0]*6 if key.startswith("t3_") else 0
                terms[idx]=obj;cert[group].append(obj)
            obj=terms[idx]
            if r["kind"]=="S":
                for v in r["V"]:obj["V_int"].append([factor(z,mu) for z in v])
            elif isinstance(obj["y_int"],list):obj["y_int"][a]+=round(mu*G*G)
            else:obj["y_int"]+=round(mu*G*G)
    cert["sos_blocks"]=[dict(label=k,V_int=v,nf=len(v[0])) for k,v in sos.items()]
    f=D/(f"cert_{b.numerator}_{b.denominator}.json");f.write_text(json.dumps(cert,separators=(",",":")),encoding="utf-8")
    return f
def check(b,cfg="A"):
    f=export(b,cfg);start=time.monotonic();erik.ast_audit_self();cols,cert,all_g=erik.verify_n8(str(f),return_L=True)
    hh=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
    write(f"global_reweight_{b.numerator}_{b.denominator}_receipt.json",dict(beta=str(b),maximum=str(max(cols)),decimal=float(max(cols)),negative=sum(x<0 for x in cols),minimum=str(min(cols)),worst=int(cols.index(max(cols))),seconds=time.monotonic()-start,cert_bytes=f.stat().st_size,cert_sha256=hh(f),verifier_sha256=hh(Path(erik.__file__)),columns=list(map(str,cols))))
if __name__=="__main__":check(F(sys.argv[1]),sys.argv[2] if len(sys.argv)>2 else "A")



