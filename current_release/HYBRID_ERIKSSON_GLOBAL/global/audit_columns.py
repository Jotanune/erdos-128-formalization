from common import *
import inspect
def extract(beta,variant):
    # Instrumented read-only derivative of Lluis Eriksson's MIT verifying routine.
    # This exports individual valid terms; it does not advertise certificate acceptance.
    import verify_zero_float as ev
    cert=json.loads((EXT/"certificates"/"erdos128_n8_31_1250.json").read_bytes())
    cert["beta_num"]=beta.numerator;cert["beta_den"]=beta.denominator
    write("coeff_input_"+variant+".json",cert)
    code=inspect.getsource(ev.verify_n8).split("    max_L = max(L_frac)")[0]
    code=code.replace("L_frac = [Fraction(0)] * M","L_frac = [Fraction(0)] * M\n    parts = {}\n    def add(part,h,v):\n        ar=parts.setdefault(part,[Fraction(0)]*M);ar[h]+=v")
    patterns=[("alpha_rho * (Fraction(ec, 56) - 8 * beta)","edge"),("Fraction(acc, denom0)","0"),("Fraction(acc, denom2)","2"),("Fraction(acc, denom4)","4"),("Fraction(acc, denom6)","6"),("Fraction(acc, denom_k1)","k1"),("Fraction(acc_k2v, denom_k2v) + Fraction(acc_e2, denom_e2_int)",None),("Fraction(acc, denom_3)","t3"),
        ("Fraction(acc_up, denom_4) + Fraction(acc_v, denom_k2v)",None)]
    for st,part in patterns:
        old="L_frac[h] += "+st
        if not part:
            left,right=st.split(" + ");a,b=("k2v","e2") if "acc_e2" in st else ("t4","v4")
            new=f'add("{a}",h,{left});add("{b}",h,{right})'
        else:new=f'add("{part}",h,{st})'
        assert code.count(old)==1,st
        code=code.replace(old,new)
    code+="    return parts\n";ns=dict(vars(ev))
    if variant.startswith("cap"):
        from upt import strengthened_theta
        @lru_cache(None)
        def new(b,delta,k,lam,is_bip=False):
            if not is_bip:return ev.up_coeffs_exact(b,delta,k,lam,False)
            theta=strengthened_theta(b,delta,k,lam,F(3197,10000));aa=theta/(2*lam);aq=1-theta;a0=theta*lam/2
            return (F(1,2)-delta,F(1,2)+delta,a0/2,-4*b*a0-2*b,-4*b*aq,-4*b*aa-2*b,k,-k+aa/2,-delta+aq/2)
        ns["up_coeffs_exact"]=new
    exec(code,ns);parts=ns["verify_n8"](D/("coeff_input_"+variant+".json"))
    savep("components_"+variant+".pkl.gz",parts)
    sums=[sum(col) for col in zip(*parts.values())];w=weights();print(variant,max(sums),float(sum(x*o for x,o in zip(w,sums))),flush=True)
if __name__=="__main__":
    sys.path.insert(0,str(D.parent/"audit"))
    for v in sys.argv[1:]:extract(F(31,1250) if v=="original" else T,v)

