"""Fingerprint the original regional exclusions and the actual R2/R3 application."""
import json

from colored_exact_contraction import BASE,sha

def prior():
    root=BASE.parent
    out={}
    entries=[("lowCut","03",("411/10000","489/20000")),("outsideMass","05",("3/8","23/50","489/20000")),
             ("upperMass","07",("4339/10000","488999/20000000")),("lowDensity","08",("151/1000","48899/2000000")),
             ("affine","09",("151/1000","3/20","488899/20000000"))]
    for field,index,tags in entries:
        d=root/"nexus_bound"/"cycles"/("b"+index)
        a=d/"audit.md"; primary=a.read_text(encoding="utf-8").splitlines()[2]
        assert "VALID_WITH_SCOPE" in primary and all(x in primary for x in tags),(field,primary)
        files=[a,d/"checks_auditor.json",d/"brief_auditor.json",d/"audit_certificate.py"]
        ck,brief=(json.loads(p.read_bytes()) for p in files[1:3])
        assert ck["brief_sha256"]==brief["brief_sha256"]
        out[field]={"mathematical_scope":primary,"scope_line":3,"canonical_brief":brief["brief_sha256"],
                    "files":{p.relative_to(root).as_posix():sha(p) for p in files}}
    for name,num,marker in (("AGENT1_ROUND2_REPORT.md",34,"4339/10000"),("AGENT1_ROUND3_REPORT.md",106,"cuña ya certificada en R2")):
        p=root/"agent_489_boxes"/name
        assert marker in p.read_text(encoding="utf-8").splitlines()[num-1]
        out[name]={"path":p.relative_to(root).as_posix(),"line":num,"sha256":sha(p)}
    for rel,n,tags in (("Investigacion_Posterior/26_cota_cubica.md",9,("1.1","1.6","1/16","1/36")),
                       ("agent_489_boxes/AGENT1_ROUND3_REPORT.md",104,("919/2500","L04")),
                       ("nexus_bound/cycles/b04/cubic_repair.md",5,("163/500","Balogh"))):
        path=root/rel;line=path.read_text(encoding="utf-8").splitlines()[n-1]
        assert all(t in line for t in tags)
        out[rel+"#"+str(n)]={"path":rel,"line":n,"sha256":sha(path),"scope":line}
    return out

if __name__=="__main__":
    print("Regional predecessors, original applications and published partition references:",len(prior()))
