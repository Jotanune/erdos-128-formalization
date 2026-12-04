from common import *
import inspect,hashlib
sys.path.insert(0,str(D.parent/"audit"/"pydeps"))
sys.path.insert(0,str(D.parent/"audit"))
sys.path.insert(0,str(D.parent/"structural"))
import verify_cross_and_graphons as vk
from verify_hybrid import coefficients
from upt import strengthened_theta
from verify_structural import named,true_beta
def run(b):
    cert=rd(f"cert_{b.numerator}_{b.denominator}.json");cols=list(map(F,rd(f"hybrid_{b.numerator}_{b.denominator}_receipt.json")["columns"]))
    src=inspect.getsource(vk.direct_graphon_L)
    # Only the four aggregated coefficient calls inside certificate-term loops receive the variant.
    lines=src.splitlines();count=0
    for i,line in enumerate(lines):
        if "cs = up_coeffs_exact(beta, delta, kap, lam," in line and any("for nt in cert[" in s for s in lines[max(0,i-8):i]):
            # Exclude unconditional test loops if they start after an adjacent certificate iteration.
            if not any('nt["lam"]' in s for s in lines[max(0,i-6):i]):continue
            lines[i]=line.replace("cs = up_coeffs_exact(beta","cs = coefficients(nt,beta");count+=1
    assert count==4,count
    ns=dict(vars(vk),coefficients=coefficients);exec("\n".join(lines),ns);direct=ns["direct_graphon_L"]
    start=time.monotonic();g=graphs();res=[]
    for name,G in (("C5",vk.make_c5()),("Asymmetric7",vk.make_asym7())):
        p=vk.exact_blowup_p8(G,g[8][0]);value=sum(v*m for v,m in zip(cols,p));vv=direct(G,cert,g,check_soundness=False);assert vv==value
        res.append(dict(graph=name,pairing=str(vv),residual="0"));print(name,"zero",flush=True)
    physical=[]
    for name,G in named().items():
        n=len(G)
        for caps in ([1]*n,[1+(3*i+2)%7 for i in range(n)]):
            N=sum(caps);bt=true_beta(G,caps);w=[F(k,N) for k in caps];rho=sum((w[i]*w[j] for i,j in itertools.product(range(n),repeat=2) if G[i][j]),F(0));vals=[]
            for t,ti,part,lam in ((2,0,[1,2,3],F(1,12)),(3,cert["rule3_specs"][0]["ti"],cert["rule3_specs"][0]["pats"],F(1,10))):
                templ=g[t][1][ti]
                for roots in itertools.product(range(n),repeat=t):
                    if any(G[roots[i]][roots[j]]!=templ[i][j] for i,j in itertools.combinations(range(t),2)):continue
                    att=[sum(G[r][v]<<j for j,r in enumerate(roots)) for v in range(n)];U=[k in part for k in att];s=1-2*sum(w[i] for i in range(n) if U[i])
                    ru=sum((w[i]*w[j] for i,j in itertools.product(range(n),repeat=2) if G[i][j] and U[i] and U[j]),F(0));rd0=sum((w[i]*w[j] for i,j in itertools.product(range(n),repeat=2) if G[i][j] and not U[i] and not U[j]),F(0))
                    if bt:
                        theta=strengthened_theta(bt,F(0),F(1,2),lam,F(1,2));co=coefficients({"theta":[theta.numerator,theta.denominator]},bt,F(0),F(1,2),lam,True)
                    else:co=erik.up_coeffs_exact(bt,F(0),F(1,2),lam,True)
                    mon=(ru,rd0,rho,1,s,s*s,s*(rd0-ru),s*s*rho,s*rho);sl=sum(v*q for v,q in zip(co,mon));assert sl>=0,(name,roots,sl)
                    vals.append(sl)
            physical.append(dict(graph=name,caps=caps,b=str(bt),roots=len(vals),min_slack=str(min(vals))));print(name,bt,len(vals),flush=True)
    write(f"cross_{b.numerator}_{b.denominator}.json",dict(seconds=time.monotonic()-start,source_sha256=hashlib.sha256(Path(vk.__file__).read_bytes()).hexdigest(),local_checks=physical,unlabeling=res))
if __name__=="__main__":run(F(sys.argv[1]))
