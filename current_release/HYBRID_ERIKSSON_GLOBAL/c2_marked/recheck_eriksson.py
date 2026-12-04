"""Independent exact reconstruction of the Eriksson portion on all 410 hosts using his MIT kernel."""
import os
for t in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[t]="3"
from pathlib import Path
import math,sys,inspect,json,hashlib,time,gzip,pickle
from fractions import Fraction as F
import numpy as np
from collections import defaultdict
H=Path(__file__).resolve().parents[1];out=H/"c2_marked"
sys.path.insert(0,str(H/"sources"/"second"/"verify"));import verify_zero_float as kernel
sys.path.insert(0,str(H/"global"));from global_sdp import ucoeff
from export_sos import evaluate
def read(p):return json.loads(p.read_bytes())
def write(p,x):p.write_text(json.dumps(x,default=str,indent=1),"utf-8")
def triple(q):return [q.numerator,q.denominator]
def verify(tag, target=None, mode="retarget", supplied=None):
    root=H/"c2_global";data=supplied["rules"] if supplied else read(root/(tag+"_dual.json"));src=read(H/"global"/"coeff_input_original.json");T=F(489,20000)
    if target is not None:
        T=F(target);tag=mode+"_"+str(T).replace("/","d")
        packet0=read(out/(tag+".json"));data=packet0["rules"]
    if supplied is not None:
        T=supplied["b"];tag=supplied["name"];data=supplied["rules"]
    chosen=[r for r in data if r["family"].startswith(("gram_","e2","t4_","nebase","edgesh","edgebase","t3_"))]
    others=[r for r in data if r not in chosen];D=math.lcm(*(F(z["weight"]).denominator for z in chosen))
    ref=dict(src,denom=D,beta_num=T.numerator,beta_den=T.denominator,sos_blocks=[],alpha_rho_int=0,k1_ex_lin_int=[0]*12,ne_v6_lin_int=[0]*15,
        k2_sos_V_int=[],ne_v4_sos_V_int=[],she_sos_V_int=[],ne_v6_sos_V_int=[],v9_2k2_sos_V_int=[],v8_2k2_a_int=0,v8_2k2_b_int=0,
        e2_lin_terms=[],e2_sos_terms=[],e2q_terms=[],t3_terms=[],t4_terms=[])
    cache={};groups=defaultdict(list);coeffs={};params=[]
    for r in chosen:
        key=r["family"];w=F(r["weight"]);assert w>0
        mu=w*D**2;assert mu.denominator==1;mu=int(mu)
        if key.startswith("gram_") or key in ("nebase","edgesh","edgebase"):
            assert r["kind"]=="S" and r["den"]==40320
            if key.startswith("gram_"):assert list(map(F,r["coeff"]))==[1]
            else:assert list(map(F,r["coeff"]))==[1,-T];mu*=4
            groups[key].extend((v,mu) for v in r["V"]);continue
        co=list(map(F,r["coeff"]));bip=True if key.startswith("e2") else src["rule"+key[1]+"_specs"][int(key[3:])]["is_bip"]
        possibilities=[]
        for d,k in ((F(0),F(0)),(F(0),F(1,2)),(F(1,2),F(0)),(F(-1,2),F(0))):
            for l in map(F,"1/100 1/40 1/20 1/12 1/8 1/5 3/10 1/2 4/5 1/50 1/25 3/50 2/25 1/10 13/100 17/100 11/50 3/10 9/20".split()):
                for cap in (("mantel",supplied["hi"] if supplied else F(3197,10000)) if bip else (None,)):
                    if ucoeff(T,d,k,l,cap)==co:possibilities.append((d,k,l,cap))
        assert possibilities,key
        d,k,l,cap=possibilities[0];nt=dict(lam=triple(l),delta=triple(d),kap=triple(k))
        arg=(d,k,l,bool(bip));assert arg not in coeffs or coeffs[arg]==co
        coeffs[arg]=co;params.append(dict(family=key,d=d,k=k,lam=l,cap=cap,bip=bip))
        if key=="e2sos":
            ident=len(cache)+1;V=np.asarray(r["V"],dtype=object);cache[ident]=(V.T@V*mu).tolist()
            ref["e2_sos_terms"].append(dict(nt,V_int=[[ident]]))
        elif key=="e2lin":
            ys=[0]*15;ys[int(r["index"])]=mu;ref["e2_lin_terms"].append(dict(nt,y_int=ys))
        elif key.startswith("t4_"):
            assert r["index"]==0;ref["t4_terms"].append(dict(nt,rule_idx=int(key[3:]),y_int=mu))
        elif key.startswith("t3_"):
            ys=[0]*6;ys[int(r["index"])]=mu;ref["t3_terms"].append(dict(nt,rule_idx=int(key[3:]),y_int=ys))
        else:raise ValueError(key)
    for k,items in groups.items():
        n=len(items[0][0]);V=np.asarray([z for z,w in items],dtype=object);assert V.shape==(len(items),n)
        mu=np.array([v for z,v in items],dtype=object);ident=len(cache)+1;cache[ident]=(V.T@(V*mu[:,None])).tolist()
        if k.startswith("gram_"):
            ref["sos_blocks"].append(dict(label=k.replace("gram_","t"),nf=n,V_int=[[ident]]))
        else:ref[dict(nebase="ne_v4_sos_V_int",edgesh="she_sos_V_int",edgebase="k2_sos_V_int")[k]]=[[ident]]
    packet=out/("kernel_input_"+tag+".json");write(packet,ref)
    def weighted_gram(v,n):
        assert len(v)==len(v[0])==1
        mat=cache[v[0][0]];assert len(mat)==len(mat[0])==n
        return mat
    def up(b,d,k,l,is_bip):
        assert b==T
        return coeffs[d,k,l,is_bip]
    code=inspect.getsource(kernel.verify_n8)
    # This kernel computes a subtotal. Its original negativity test is for a whole certificate.
    # Return that subtotal immediately, before the original verdict, for the independent sum below.
    needle="    max_L = max(L_frac)";assert code.count(needle)==1
    code=code.split(needle)[0]+"    return L_frac, cert, all_g\n"
    ns=dict(vars(kernel),gram_int=weighted_gram,up_coeffs_exact=up);exec(code,ns)
    v=ns["verify_n8"](str(packet),True)[0]
    if supplied is not None:catalog=(None,None,{})
    elif target is None:
        with gzip.open(root/(tag+"_catalog.pkl.gz"),"rb") as stream:catalog=pickle.load(stream)
    else:
        sys.path.insert(0,str(root))
        import replay,edge_flags,trial,halfcut
        edge_flags.T=trial.T=halfcut.T=T
        with gzip.open(H/"global"/"master_EG_489_20000_catalog.pkl.gz","rb") as stream:base=pickle.load(stream)[2]
        catalog=(None,None,{**base,**replay.generated(data,F(151,500),F(3197,10000))})
    nsp=dict(evaluate.__globals__);old=nsp["loadp"];nsp["loadp"]=lambda name:catalog if name=="hybrid_catalog.pkl.gz" else old(name)
    exec(inspect.getsource(evaluate),nsp)
    a=nsp["evaluate"](chosen,"hybrid");b=supplied["regional"] if supplied is not None else nsp["evaluate"](others,"hybrid")
    dif=[x-y for x,y in zip(v,a)];print("Eriksson errors",sum(x!=0 for x in dif),min(dif),max(dif),flush=True)
    total=[x+y for x,y in zip(v,b)];receipt=supplied["receipt"] if supplied else (read(root/(tag+"_receipt.json")) if target is None else dict(maximum=packet0["worst"],ceilings=packet0["ceilings"]))
    assert not any(dif) and len(total)==410 and max(total)==F(receipt["maximum"])<0
    assert list(map(F,receipt["ceilings"]))==total
    write(out/("external_counter_"+tag+".json"),dict(count=410,terms=supplied["all_terms"] if supplied else len(data),published_kernel_terms=len(chosen),other_terms=(supplied["all_terms"]-len(chosen)) if supplied else len(others),
        certified_max=str(max(total)),argmax=total.index(max(total)),differences=0,comparisons="Exact Eriksson subtotal through a separate MIT permutation kernel; regional physical lifts rely on their dedicated replays.",params=params,columns=total,
        kernel_sha=hashlib.sha256(Path(kernel.__file__).read_bytes()).hexdigest(),dual_sha=hashlib.sha256((supplied["path"] if supplied else (root/(tag+"_dual.json") if target is None else out/(tag+".json"))).read_bytes()).hexdigest()))
if __name__=="__main__":verify(*sys.argv[1:])

