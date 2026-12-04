from common import *

def replay(b=F(31,1250),cap=None,return_parts=False):
    raw=loadp("physical.pkl.gz")
    ref=loadp("components_original.pkl.gz")
    cert=rd("coeff_input_original.json");D2=cert["denom"]**2
    acc={family:np.zeros(410,dtype=object) for family in ("k1","k2v","v4","e2","t3","t4")}
    agg={}
    def submit(family,key,weights,terms,scale=1):
        col=np.array(weights,dtype=object).reshape(-1,1)*np.array(terms,dtype=object).reshape(1,-1)
        if (family,key) not in agg:agg[family,key]=np.zeros(col.shape,dtype=object)
        agg[family,key]+=col*F(scale)
    for (family,key),src in {
        ("k1","k1"):"k1_ex_lin_int",("k2v","edgebase"):"k2_sos_V_int",
        ("k2v","nebase"):"ne_v4_sos_V_int",("k2v","edgesh"):"she_sos_V_int",
        ("k2v","nesh"):"ne_v6_sos_V_int",("k2v","v6"):"ne_v6_lin_int",
        ("v4","v9"):"v9_2k2_sos_V_int",("v4","v8a"):"v8_2k2_a_int",("v4","v8b"):"v8_2k2_b_int"}.items():
        val=np.array(cert[src],dtype=object)
        if val.ndim==2:val=val.T@val
        submit(family,key,val,[1,-b],F(1,4))
    for group in ("e2_lin_terms","e2_sos_terms","e2q_terms","t3_terms","t4_terms"):
        for nt in cert[group]:
            de=F(*nt["delta"]);k=F(*nt["kap"]);key=group;fam="e2";bip=True
            if group.startswith("t"):
                fam=group[:2];rules=cert["rule"+group[1]+"_specs"];ix=nt["rule_idx"];key=fam+"_"+str(ix);bip=rules[ix]["is_bip"]
            if group=="e2q_terms":
                key="quartic";t=F(*nt["t"])
                q0=t*(1+2*t)/(2*(1+t)**2);q2=(1+2*t+3*t*t)/(2*t*(1+t)**2);q4=-1/(2*t*(1+t)**2);a=F(1,2)+de
                coeff=[-4*b*q0-2*b,-4*b*q2-2*b,-4*b*q4,q0/2,q2/2-k,q4/2,1-a,a,k,-de]
            else:
                if bip and cap:
                    from global_sdp import ucoeff
                    coeff=ucoeff(b,de,k,F(*nt["lam"]),cap)
                else:coeff=erik.up_coeffs_exact(b,de,k,F(*nt["lam"]),bip)
            if group=="e2_sos_terms":
                key="e2sos";V=np.array(nt["V_int"],dtype=object);W=V.T@V
            else:
                W=nt["y_int"]
                if group=="e2_lin_terms":key="e2lin"
            submit(fam,key,W,coeff)
    for (family,key),q in agg.items():
        den=math.lcm(*(F(z).denominator for z in q.ravel()));p=np.array([int(z*den) for z in q.ravel()],dtype=object)
        out=raw[key].reshape(410,-1).astype(object)@p
        acc[family]+=[F(o,den*D2*40320) for o in out]
    if return_parts:
        acc.update({k:ref[k] for k in ("0","2","4","6")})
        alpha=F(cert["rho_alpha_int"],D2) if "rho_alpha_int" in cert else F(1)
        for k,r in enumerate(ref["edge"]):
            rho=F(sum(map(sum,graphs()[8][1][k])),56)
            if rho!=8*F(31,1250):
                alpha=r/(rho-8*F(31,1250));break
        acc["edge"]=[alpha*(F(sum(map(sum,A)),56)-8*b) for A in graphs()[8][1]]
        return acc
    res={}
    for k in acc:
        diff=acc[k]-ref[k];res[k]=dict(different=int(sum(z!=0 for z in diff)),maximum_error=str(max(map(abs,diff))))
        print(k,res[k])
    write("kernel_crosscheck.json",res)
    assert all(v["different"]==0 for v in res.values())
if __name__=="__main__":replay()

