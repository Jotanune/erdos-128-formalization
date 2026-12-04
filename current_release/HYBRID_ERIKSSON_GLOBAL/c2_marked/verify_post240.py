"""Audit lower-threshold half prices on their own domains, recording the actual cut premise."""
import os
for opt in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]="3"
from pathlib import Path
from fractions import Fraction as F
import inspect,json,hashlib,sys
import verify_c4_slab as c4
P=c4.P;H=c4.H;C=c4.C
def verify_one(path,world):
    data=json.loads(path.read_bytes());b=F(data["b"]);l=F(data["lo"]);h=F(data["hi"])
    assert F(1,50)<b<=F(3,125) and 8*b<=l<h<=F(1,2)
    if world:assert not any(label[0] in ("mincut","cut_R") for label,mu in data["active_rows"])
    else:assert F(1243,5000)<=l<h<=F(3197,10000)
    # This kernel checks arithmetic implications within a fixed graph having all the recorded premises.
    # A universal theorem additionally needs a separate proof that either such a graph or a cheap half exists.
    f=c4.verify_slab.run;src=inspect.getsource(f)
    start='assert F(3,125)<=b and F(1243,5000)<=lo<=hi<=F(3197,10000)'
    assert src.count(start)==1
    src=src.replace(start,'assert 0<b and 8*b<=lo<hi<=F(1,2)')
    token='        if len(label)==4 and label[1] in ("L","S"):'
    src=src.replace(token,'''        if len(label)==1:
            regional+=mu*extra(key,b,lo,hi);continue
'''+token).replace('name="slabcheck_"+path.stem[5:]','name="audit_"+path.stem')
    ns=dict(f.__globals__,extra=c4.extra);exec(compile(src,"exact_unconditional_or_cut_floor","exec"),ns);ns["run"](path)
if __name__=="__main__":
    for tag in sys.argv[1:]:
        p=C/(tag+".json")
        if "partition" in tag:
            for name,l,h,m in json.loads(p.read_bytes())["accepted"]:
                output=P/("external_counter_audit_"+name+".json");params=C/(name+".json")
                if not output.exists() or json.loads(output.read_bytes())["dual_sha"]!=hashlib.sha256(params.read_bytes()).hexdigest():verify_one(params,False)
        else:verify_one(p,tag.startswith("world"))
