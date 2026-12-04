"""Add official objects for measure-dense families without changing the existing measure image."""
import base64
import hashlib
import http.client
import json
import os
from pathlib import Path
import subprocess
import sys
import time
from measure_dependencies import WORK,MATH,OLD,SUITE,COMMIT,HOST,imports,read,digest,verified_source,git,save

sys.path.insert(0,str(SUITE/"lean_suite"))
from serial_slot import lean_slot
EXTRA = SUITE/"build/measure_separability"
ROOT = "Mathlib.MeasureTheory.Measure.SeparableMeasure"

def wsl(*cmd, **kwargs):
    rel="/mnt/"+SUITE.drive[0].lower()+SUITE.as_posix()[2:]
    return subprocess.run(["wsl","-d","Ubuntu-24.04","--user","root","--cd",rel,"--exec","env",
            "OMP_NUM_THREADS=1","OPENBLAS_NUM_THREADS=1","MKL_NUM_THREADS=1","RAYON_NUM_THREADS=1",
            "TMPDIR="+rel+"/lean_suite/.tmp",*cmd],timeout=60,check=True,**kwargs)

def prepare(root=ROOT, extra=EXTRA):
    relative=extra.relative_to(SUITE).as_posix()
    extra.mkdir(exist_ok=True)
    old=read(WORK/"closure.json")
    rows=[]; sources={}
    def add(name):
        if name in old or name in sources or name.split(".")[0] in ("Lean","Init","Std","Lake"):return
        path=Path(*name.split(".")).with_suffix(".lean")
        key=git("rev-parse",COMMIT+":"+path.as_posix()).strip()
        src=verified_source(MATH/path,key)
        for dep in imports(src):add(dep)
        sources[name]={"blob":key,"source_sha256":hashlib.sha256(src.encode()).hexdigest()}
        rows.append({"name":name,"source":src})
    add(root)
    assert rows and git("rev-parse","HEAD").strip()==COMMIT
    seed=extra/"seed.jsonl"; batch=extra/"batch.jsonl"
    seed.write_text("\n".join(json.dumps({"moduleName":n,"value":r["hash"]}) for n,r in old.items()),encoding="utf-8")
    batch.write_text("\n".join(json.dumps(row) for row in rows),encoding="utf-8")
    with lean_slot():
        run=wsl("timeout","-k","0.1","59","unshare","--mount","--propagation","private",
              "bash","tools/measure_hash.sh",seed.relative_to(SUITE).as_posix(),batch.relative_to(SUITE).as_posix(),
              capture_output=True,encoding="utf-8")
    values=[json.loads(line) for line in run.stdout.splitlines() if line]
    assert [r["name"] for r in values]==list(sources)
    stage=extra/"stage";stage.mkdir(exist_ok=True)
    allowed=set(old);records={}
    for info in values:
        name=info["name"];file=info["archive"]
        assert set(info["imports"])<=allowed and len(file)==21 and file.endswith(".ltar")
        allowed.add(name)
        for attempt in range(3):
            connection=http.client.HTTPSConnection(HOST,timeout=25)
            try:
                connection.request("GET","/mathlib4/f/"+file)
                response=connection.getresponse();data=response.read()
                assert response.status==200 and len(data)==int(response.getheader("Content-Length"))
                encoded=base64.b64encode(hashlib.md5(data).digest()).decode()
                assert response.getheader("Content-MD5")==encoded and data[:4]==b"LTR2"
                break
            except (OSError,http.client.HTTPException):
                if attempt==2:raise
                time.sleep(attempt+1)
            finally:connection.close()
        (extra/file).write_bytes(data)
        records[name]=dict(sources[name],**info,archive_sha256=hashlib.sha256(data).hexdigest())
    files=[str((extra/r["archive"]).relative_to(SUITE).as_posix()) for r in values]
    script='set -eu\nbase="$(pwd -P)"\ncd "{relative}/stage"\nfor f in "$@"; do "$base/../agent_spectral_martingale/r3_cache/leantar" --jobs 1 -x "$base/$f"; done'
    wsl("bash","-c",script.replace("{relative}",relative),"extract",*files)
    extra_obj=stage/".lake/build/lib/lean"
    for name in records:records[name]["olean_sha256"]=digest(extra_obj/Path(*name.split(".")).with_suffix(".olean"))
    preview=extra/"supplement.pending.sqfs"
    if preview.exists():preview.unlink()
    wsl("mksquashfs",relative+"/stage/.lake/build/lib/lean",
        relative+"/supplement.pending.sqfs","-noappend","-processors","1","-comp","lz4",
        "-no-progress","-all-root","-all-time","0","-mkfs-time","0",capture_output=True)
    image=extra/"supplement.sqfs";preview.replace(image)
    save(extra/"receipt.json",{"commit":COMMIT,"root":root,"base_closure_sha256":digest(WORK/"closure.json"),
        "image_sha256":digest(image),"records":records})
    print(f"{len(records)} official objects added")

if __name__=="__main__":
    if sys.argv[1:]==["--simple-graph"]:
        prepare("Mathlib.Combinatorics.SimpleGraph.Basic", SUITE/"build/graph_objects")
    elif not sys.argv[1:]:
        prepare()
    else:
        raise SystemExit("Expected --simple-graph or no arguments")

