"""Resume one family of original orbit checks, choosing chunk size from measured Lean time."""
import json,re,subprocess,sys
from pathlib import Path
from colored_exact_contraction import BASE,sha
from colored_gram_orbit_tables import chunk as gram
from colored_ordinary_orbit_tables import chunk as ordinary
from colored_mark_orbit_tables import chunk as marked

FAMILIES={
    "gram":(1031,16,"Main_ColoredGramOrbit",gram),
    "ordinary":(1031,1,"Main_ColoredOrdinaryOrbit",ordinary),
    "marked":(5927,64,"Main_ColoredMarkedOrbit",marked),
}
S=BASE/"lean_suite"
def verified(name):
    p=S/(name+".lean");obj=p.with_suffix(".olean");r=S/"receipts"/(name+".json")
    if not all(q.exists() for q in (p,obj,r)):
        return None
    d=json.loads(r.read_bytes())
    imports=[k for k in re.findall(r"^import ([\w.]+)$",p.read_text(encoding="utf-8"),re.M) if (S/(k+".lean")).exists()]
    if d["source"]==sha(p) and d["olean"]==sha(obj) and d.get("local_import_sha256")=={k:sha(S/(k+".olean")) for k in imports}:
        return d

def run(kind,compressed=False):
    total,first,stem,make=FAMILIES[kind]
    if compressed:
        assert kind in ("ordinary","marked") and verified("Main_ColoredEfficientOrbits")
        from colored_fast_chunks import chunk
        make=lambda lo,length:chunk(kind,lo,length)
    target=BASE/"build"/("colored-orbit-"+kind+".json")
    records=[];start=0;size=first
    saved={r["start"]:r for r in json.loads(target.read_bytes())["batches"]} if target.exists() else {}
    while start<total:
        name=stem+f"{start:04}";p=S/(name+".lean")
        m=min(total-start,saved.get(start,{}).get("length",size))
        for attempt in range(5):
            previous=saved.get(start,{})
            if compressed and previous.get("length")==m and p.is_file() and previous.get("source")==sha(p):
                src=p.read_bytes()
            else:
                src=make(start,m).encode()
            if not p.exists() or p.read_bytes()!=src:p.write_bytes(src)
            r=verified(name)
            if r:break
            cmd=[sys.executable,"-B",str(BASE/"tools/colored_compile_local.py"),name]
            code=subprocess.call(cmd)
            if code==0:
                r=verified(name);assert r,name;break
            error=(BASE/"build"/("colored-build-"+name+".log")).read_text(encoding="utf-8")
            elapsed=re.match(r"^\S+ ([0-9.]+)\s*$",error)
            killed=(code in (9,124,137) and elapsed and float(elapsed[1])>=57)
            if not killed and not any(w in error for w in ("Timeout","exit status 124","timed out","code 124"," 59.")):
                raise RuntimeError(f"{name} has a mathematical or elaboration error; see its diagnostic.")
            if m==1:raise RuntimeError(f"Single-orbit time budget exceeded in {name}")
            m=max(1,m//2)
        else:raise RuntimeError(f"Budget calibration failed in {name}")
        records.append(dict(start=start,length=m,seconds=r["seconds"],module=name,source=r["source"],olean=r["olean"]))
        start+=m
        # The fixed elaboration time is measured by the reader modules. Cap
        # growth to 2x, then target 32s. Dense later types can be more costly.
        effective=max(2.0,r["seconds"]-10)
        size=min(512,max(1,int(m*20/effective)),2*m)
        payload=dict(family=kind,population=total,verified=start,batches=records)
        tmp=target.with_suffix(".tmp");tmp.write_text(json.dumps(payload,indent=2)+"\n",encoding="utf-8");tmp.replace(target)
        print(kind,start,total,round(r["seconds"],2),flush=True)
    return records

if __name__=="__main__":run(sys.argv[1],"--compressed" in sys.argv[2:])
