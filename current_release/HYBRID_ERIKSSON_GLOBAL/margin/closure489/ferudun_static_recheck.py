import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
from pathlib import Path
from urllib.request import urlopen, Request
from urllib.parse import urljoin
from hashlib import sha256
import re, json, io, tarfile, zipfile, pickletools

base=Path(__file__).resolve().parent
prior=base.parents[2]/"Investigacion_Posterior/AUDITORIA_CONSOLIDACION/FERCTRL_GITHUB_20261112"
target=["prove_cert.py","flag_exact.py","cp_cache.pkl","c5lift_cache.npz","horn_cert_state_it16.pkl","cache_n9.pkl"]
def get(url):
    with urlopen(Request(url,headers={"User-Agent":"scientific-reproducibility-audit/1.0","Accept":"*/*"}),timeout=30) as f:
        return f.read()
def hashed(buf): return sha256(buf).hexdigest()
api="https://api.github.com/repos/AlperTheKing/ErdosProblems/"
getjson=lambda url:json.loads(get(url))
out={}
import subprocess
gitdir=base/"ferudun_trees"
def git(args): return subprocess.check_output(["git","-c","safe.directory="+gitdir.as_posix(),"-C",str(gitdir)]+args,timeout=40)
head=git(["rev-parse","origin/main"]).decode().strip()
out["github_head"]=head
def names(ref): return git(["ls-tree","-r","--name-only",ref]).decode().splitlines()
tree=names(head)
out["github_tree_count"]=len(tree)
out["target_paths"]={n:[p for p in tree if p.split("/")[-1]==n] for n in target}
out["current_scripts"]={}
for n in target[:2]+["complete_v2_cert.py"]:
    source="bridge/flagsdp/"+n
    data=git(["show",head+":"+source])
    out["current_scripts"][n]=dict(sha256=hashed(data),same_as_november=data==(prior/n).read_bytes())
out["github_other_branch_head"]=git(["rev-parse","origin/codex/prooflar-certificates"]).decode().strip()
out["all_other_branch_targets"]={n:[p for p in names(out["github_other_branch_head"]) if p.split("/")[-1]==n] for n in target}
out["refs"]=git(["ls-remote","--heads","--tags","origin"]).decode().splitlines()
arxiv="https://arxiv.org/abs/2606.28041"
abshtml=get(arxiv).decode()
out["arxiv_versions"]=sorted(set(re.findall(r"\[v(\d+)\]",abshtml)))
tarurl="https://arxiv.org/src/2606.28041v1"
byt=get(tarurl)
out["arxiv_src_sha256"]=hashed(byt)
with tarfile.open(fileobj=io.BytesIO(byt)) as tar:
    fs={m.name.split("/")[-1]:tar.extractfile(m).read() for m in tar if m.isfile()}
out["arxiv_files"]={p:hashed(b) for p,b in fs.items()}
out["arxiv_missing"]=[n for n in target if n not in fs]
summ=fs["SHA256SUMS"].decode().splitlines()
for line in summ:
    if line.strip():
        h,n=line.split(None,1)
        assert hashed(fs[n.lstrip("*").split("/")[-1]])==h
out["arxiv_manifest_verified"]=len(summ)
for n in ["v2_cert_complete.pkl","horn_dual.pkl","mom_term_exact.pkl"]:
    # Static opcode read only. List human-readable field names, without executing the payload.
    strs=[arg for op,arg,pos in pickletools.genops(fs[n]) if op.name in {"SHORT_BINUNICODE","BINUNICODE","UNICODE"} and isinstance(arg,str) and len(arg)<100]
    out[n+"_static_strings"]=sorted(set(strs))[:100]
site="https://eulersolve.org/papers/arxiv-2606-28041/"
s=get(site).decode()
links=re.findall(r'href=["\']([^"\']+\.zip)["\']',s)
links=links or [u for u in re.findall(r'href=["\x27]([^"\x27]+)["\x27]',s) if "source.zip" in u];print(links);url=urljoin(site,links[0])
z=get(url)
out["mirror_url"]=url
out["mirror_zip_sha256"]=hashed(z)
with zipfile.ZipFile(io.BytesIO(z)) as f:
    files={p.split("/")[-1]: f.read(p) for p in f.namelist() if not p.endswith("/")}
out["mirror_missing"]=[n for n in target if n not in files]
out["mirror_extra_files"]=sorted(set(files)-set(fs))
out["mirror_same_common_files"]=sorted(p for p in sorted(files.keys()&fs.keys()) if files[p]==fs[p])
out["all_sources_read_only"]=True
(base/"ferudun_static_recheck.json").write_text(json.dumps(out,indent=2)+"\n",encoding="utf-8")
print(json.dumps({k:out[k] for k in ("github_head","github_tree_count","target_paths","arxiv_versions","arxiv_missing","mirror_missing","mirror_extra_files","current_scripts")},indent=2))




