from common import *
sys.path.insert(0,str(D.parent/"audit"/"pydeps"))
import verify_cross_and_graphons as vk
import hashlib
def gate(b):
    cert=rd(f"cert_{b.numerator}_{b.denominator}.json");cols=list(map(F,rd(f"global_reweight_{b.numerator}_{b.denominator}_receipt.json")["columns"]))
    all_g=graphs();start=time.monotonic();checks=[]
    for name,G,bt in (("C5",vk.make_c5(),F(1,50)),("Petersen",vk.make_petersen(),F(1,50)),("Clebsch",vk.make_clebsch(),F(1,64))):
        x=vk.direct_graphon_L(G,cert,all_g,beta_override=bt,check_soundness=True);checks.append(dict(graph=name,threshold=str(bt),weighted_sum=str(x)));print(name,"ok",flush=True)
    residue=[]
    for name,G in (("C5",vk.make_c5()),("Asym7",vk.make_asym7())):
        p=vk.exact_blowup_p8(G,all_g[8][0]);value=sum(v*m for v,m in zip(cols,p));vv=vk.direct_graphon_L(G,cert,all_g,check_soundness=False);assert vv==value
        residue.append(dict(graph=name,pairing=str(vv),residual="0"));print(name,"zero",flush=True)
    write(f"cross_{b.numerator}_{b.denominator}.json",dict(seconds=time.monotonic()-start,source_sha256=hashlib.sha256(Path(vk.__file__).read_bytes()).hexdigest(),local_checks=checks,unlabeling=residue))
if __name__=="__main__":gate(F(sys.argv[1]))

