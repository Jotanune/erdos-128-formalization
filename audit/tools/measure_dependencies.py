"""Resolve the private measure-theory cache against the original pinned checkout."""
import hashlib
import http.client
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import urllib.parse
import urllib.request

for key in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS","RAYON_NUM_THREADS"):
    os.environ[key]="1"

SUITE=Path(__file__).resolve().parents[1]
SP=SUITE.parent/"agent_spectral_martingale"
MATH=SP/"r3_mathlib"
OLD=SP/"r3_cache"
WORK=SUITE/"build/measure_env"
COMMIT="308445d7985027f538e281e18df29ca16ede2ba3"
ROOTS=[
    "Mathlib.MeasureTheory.Integral.Bochner.Basic",
    "Mathlib.MeasureTheory.Integral.Prod",
    "Mathlib.MeasureTheory.Integral.DominatedConvergence",
    "Mathlib.MeasureTheory.Measure.Prod",
    "Mathlib.MeasureTheory.Measure.Map",
    "Mathlib.MeasureTheory.Function.LpSpace.Basic",
    "Mathlib.MeasureTheory.Function.LpSpace.Complete",
    "Mathlib.MeasureTheory.Function.L2Space",
    "Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic",
]
HOST="lakecache.blob.core.windows.net"
def save(path,data):
    temp=path.with_suffix(path.suffix+".tmp")
    temp.write_text(json.dumps(data,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
    temp.replace(path)

def read(path):
    return json.loads(path.read_text(encoding="utf-8-sig"))

def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()

def git(*args):
    return subprocess.check_output(["git","--no-optional-locks","-c","safe.directory="+MATH.as_posix(),"-C",str(MATH),*args],encoding="utf-8")

def source_tree(package):
    if package["name"]=="mathlib":
        return {name:meta.split()[2] for line in git("ls-tree","-r",COMMIT).splitlines()
                for meta,name in [line.split("\t",1)]}
    filename=WORK/(package["name"]+"_"+package["rev"]+"_tree.json")
    if not filename.exists():
        github=urllib.parse.urlparse(package["url"])
        assert github.hostname=="github.com"
        endpoint="https://api.github.com/repos"+github.path.removesuffix(".git")+"/git/trees/"+package["rev"]+"?recursive=1"
        with urllib.request.urlopen(urllib.request.Request(endpoint,headers={"User-Agent":"Erdos128-cache-audit"}),timeout=30) as f:
            tree=json.load(f)
        assert not tree["truncated"] and tree["sha"]==package["rev"]
        save(filename,{entry["path"]:entry["sha"] for entry in tree["tree"] if entry["type"]=="blob"})
    return read(filename)

def verified_source(path,expected):
    data=path.read_bytes()
    normalized=data.replace(b"\r\n",b"\n")
    for candidate in (data,normalized):
        h=hashlib.sha1(b"blob "+str(len(candidate)).encode()+b"\0"+candidate).hexdigest()
        if h==expected:
            return normalized.decode("utf-8-sig")
    raise ValueError(f"Git blob mismatch: {path}")

def imports(source):
    depth=0
    for line in source.splitlines():
        parts=[]
        for token in re.split(r"(/-|-\/|--)",line):
            if token=="--" and not depth:break
            if token=="/-":depth+=1
            elif token=="-/" and depth:depth-=1
            elif depth==0:parts.append(token)
        clean="".join(parts).strip()
        if not clean or clean in ("prelude","module"):continue
        match=re.fullmatch(r"(?:(?:public|private|meta)\s+)*import\s+(.+)",clean)
        if not match:break
        yield from match[1].split()

def prepare():
    assert git("rev-parse","HEAD").strip()==COMMIT
    assert (MATH/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.21.0"
    main={"name":"mathlib","rev":COMMIT,"url":"https://github.com/leanprover-community/mathlib4"}
    pkgs=[main,*read(MATH/"lake-manifest.json")["packages"]]
    pins={p["name"]:p["rev"] for p in pkgs}
    trees={p["name"]:source_tree(p) for p in pkgs}
    for path in ["lean-toolchain","lakefile.lean","lake-manifest.json","Cache/Hashing.lean","Cache/Lean.lean","Cache/IO.lean"]:
        verified_source(MATH/path,trees["mathlib"][path])
    for p in pkgs[1:]:
        assert (MATH/".lake/packages"/p["name"]/".r3_pinned").read_text().strip()==p["rev"]
    history={line.split()[0]:line.split()[1] for line in (OLD/"r3_required.txt").read_text(encoding="utf-8-sig").splitlines() if line.strip().endswith(".ltar")}
    seen=set()
    rows=[]
    sources={}
    def walk(name):
        if name in seen:return
        seen.add(name)
        if name.split(".")[0] in ("Init","Std","Lake","Lean"):return
        rel=name.replace(".","/")+".lean"
        pkg=next((p["name"] for p in pkgs if rel in trees[p["name"]]),None)
        if pkg is None:raise ValueError(name)
        root=MATH if pkg=="mathlib" else MATH/".lake/packages"/pkg
        raw=verified_source(root/rel,trees[pkg][rel])
        for child in imports(raw):walk(child)
        rows.append({"name":name,"source":raw})
        sources[name]={"package":pkg,"git_blob":trees[pkg][rel]}
    for name in [*ROOTS,*history]:walk(name)
    for begin in range(0,len(rows),300):
        group=rows[begin:begin+300]
        (WORK/f"batch_{begin//300:03}.jsonl").write_text("\n".join(json.dumps(x,ensure_ascii=False) for x in group),encoding="utf-8")
    save(WORK/"sources.json",{"mathlib_commit":COMMIT,"pins":pins,"roots":ROOTS,"sources":sources,"historical":history,
         "lake_manifest_sha256":digest(MATH/"lake-manifest.json"),"batches":(len(rows)+299)//300})
    print(f"{len(rows)} pinned sources, {len(history)} historical keys",flush=True)

def hashes():
    source=read(WORK/"sources.json")
    linux="/mnt/"+SUITE.drive[0].lower()+SUITE.as_posix()[2:]
    merged={}
    for i in range(source["batches"]):
        batch=WORK/f"batch_{i:03}.jsonl"; out=batch.with_suffix(".hash.json")
        key=digest(batch)
        if out.exists() and read(out)["batch_sha256"]==key:
            values=read(out)["modules"]
        else:
            (WORK/"seed.jsonl").write_text("\n".join(json.dumps({"moduleName":k,"value":v["hash"]}) for k,v in merged.items()),encoding="utf-8")
            cmd=["wsl","-d","Ubuntu-24.04","--user","root","--cd",linux,"--exec","/usr/bin/timeout","-k","0.1","59","unshare","--mount","--propagation","private","bash","tools/measure_hash.sh","build/measure_env/seed.jsonl","build/measure_env/"+batch.name]
            run=subprocess.run(cmd,capture_output=True,encoding="utf-8",timeout=60)
            if run.returncode:raise RuntimeError(run.stdout[-2300:]+run.stderr[-2300:])
            values=[json.loads(line) for line in run.stdout.splitlines() if line]
            save(out,{"batch_sha256":key,"modules":values})
        for v in values:
            assert v["name"] not in merged and all(x in merged for x in v["imports"])
            assert re.fullmatch(r"[a-f0-9]{16}\.ltar",v["archive"])
            merged[v["name"]]=v
        print("hash batch",i+1,len(merged),flush=True)
    assert set(merged)==set(source["sources"])
    for k,file in source["historical"].items():assert merged[k]["archive"]==file,(k,file,merged[k]["archive"])
    save(WORK/"closure.json",merged)

def download():
    import base64
    closure=read(WORK/"closure.json")
    directory=WORK/"downloads";directory.mkdir(exist_ok=True)
    journal=WORK/"downloads.jsonl"
    cached={x["archive"]:x for x in (json.loads(s) for s in journal.read_text().splitlines())} if journal.exists() else {}
    receipts={}
    connection=http.client.HTTPSConnection(HOST,timeout=35)
    for i,(name,meta) in enumerate(closure.items()):
        file=meta["archive"]
        prior=OLD/file
        output=directory/file
        if prior.is_file():
            record={"module":name,"archive":file,"source":"historical","sha256":digest(prior),"bytes":prior.stat().st_size}
        elif file in cached and output.is_file() and digest(output)==cached[file]["sha256"]:
            record=cached[file]
        else:
            for attempt in range(4):
                try:
                    connection.request("GET","/mathlib4/f/"+file)
                    response=connection.getresponse()
                    if response.status!=200:raise RuntimeError((name,file,response.status))
                    content=response.read()
                    assert int(response.getheader("Content-Length"))==len(content)
                    md5=base64.b64encode(hashlib.md5(content).digest()).decode()
                    assert response.getheader("Content-MD5")==md5 and content[:4]==b"LTR2",file
                    stage=output.with_suffix(".part");stage.write_bytes(content);stage.replace(output)
                    record={"module":name,"archive":file,"source":"official","sha256":hashlib.sha256(content).hexdigest(),"bytes":len(content),"content_md5":md5}
                    with journal.open("a",encoding="utf-8") as f:f.write(json.dumps(record)+"\n")
                    break
                except (OSError,http.client.HTTPException):
                    connection.close()
                    if attempt==3:raise
                    connection=http.client.HTTPSConnection(HOST,timeout=35);time.sleep(attempt+1)
        receipts[name]=record
        if (i+1)%200==0:print("cache",i+1,"/",len(closure),flush=True)
    connection.close()
    save(WORK/"archive-receipts.json",receipts)
    print("downloaded",sum(r["source"]=="official" for r in receipts.values()),"new archives",flush=True)

if __name__=="__main__":
    WORK.mkdir(parents=True,exist_ok=True)
    for stage in sys.argv[1:]:{"prepare":prepare,"hash":hashes,"download":download}[stage]()

