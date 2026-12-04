"""Independently replay any reduced cut floor, keeping its exact physical premise in the receipt."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from verify_post240 import c4,F,inspect,sys,json,hashlib,P,H,C
def check(path,I):
    data=json.loads(path.read_bytes());b,l,h=[F(data[k]) for k in ("b","lo","hi")]
    assert F(data["minimum_cut_cost"])==I and F(0)<I<=F(2,47) and 8*b<=l<h<=F(1,2)
    f=c4.verify_slab.run;src=inspect.getsource(f)
    src=src.replace("assert F(3,125)<=b and F(1243,5000)<=lo<=hi<=F(3197,10000)","assert 8*b<=lo<hi<=F(1,2)")
    src=src.replace("(mass,-F(1,25))","(mass,-floor)").replace("co=[-F(2,25),","co=[-2*floor,")
    src=src.replace('        if len(label)==4 and label[1] in ("L","S"):', '''        if len(label)==1:
            regional+=mu*extra(key,b,lo,hi);continue
        if len(label)==4 and label[1] in ("L","S"):''')
    src=src.replace('name="slabcheck_"+path.stem[5:]','name="audit_"+path.stem')
    ns=dict(f.__globals__,extra=c4.extra,floor=I);exec(compile(src,"reduced_floor_exact","exec"),ns);ns["run"](path)
def main(tag):
    part=json.loads((C/(tag+"_partition.json")).read_bytes());I=F(part["minimum_cut_cost"])
    for name,l,h,m in part["accepted"]:
        p=C/(name+".json");q=P/("external_counter_audit_"+name+".json")
        if not q.exists() or json.loads(q.read_bytes())["dual_sha"]!=hashlib.sha256(p.read_bytes()).hexdigest():check(p,I)
if __name__=="__main__":
    for tag in sys.argv[1:]:main(tag)
