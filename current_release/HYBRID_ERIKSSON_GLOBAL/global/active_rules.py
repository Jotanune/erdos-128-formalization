from global_sdp import *
b=F(sys.argv[1]);rules=rd(f"master_GU_{b.numerator}_{b.denominator}_rules.json")
all_lam=list(map(F,("1/100","1/40","1/20","1/12","1/8","1/5","3/10","1/2","4/5","1/50","1/25","3/50","2/25","1/10","13/100","17/100","11/50","3/10","9/20")))
out=[]
cert=rd("coeff_input_original.json")
for r in rules:
    key=r["family"]
    if key not in ("e2lin","e2sos") and not key.startswith(("t3_","t4_")):continue
    ix=int(key[3:]) if key.startswith(("t3_","t4_")) else None;bip=cert[f"rule{key[1]}_specs"][ix]["is_bip"] if ix is not None else True
    targets=(None,) if not bip else ("mantel",F(1,2))
    match=[(str(c),de,k,l) for l in all_lam for de,k in ((F(0),F(0)),(F(0),F(1,2)),(F(1,2),F(0)),(F(-1,2),F(0))) for c in targets if r["coeff"]==list(map(str,ucoeff(b,de,k,l,c)))]
    print(key,r.get("index"),match,flush=True);out.append((key,match))
write("active_hybrid.json",out)
