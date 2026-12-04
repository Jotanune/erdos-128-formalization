"""Audit mathematical receipts with the standard library. --full replays the original N8 verifier."""
import os
for variable in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[variable]="3"
import argparse
import hashlib
import json
import subprocess
import sys
import time
from fractions import Fraction as F
from pathlib import Path
H=Path(__file__).resolve().parent
A=H.parent/"agent_489_boxes"
def read(path):return json.loads(Path(path).read_bytes())
def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def run():
    arg=argparse.ArgumentParser()
    arg.add_argument("--full",action="store_true");arg.add_argument("--write",action="store_true")
    args=arg.parse_args();begin=time.monotonic()
    arch=read(A/"round4_verified_coverage.json")["remaining"]
    front=read(H/"regional"/"frontier.json");old=read(H/"regional"/"baseline.json")
    assert set(front)==set(arch) and all(set(front[k])==set(v) for k,v in arch.items())
    assert len(front)==16 and sum(map(len,front.values()))==3208
    for name,val in old["input_hashes"].items():assert sha(A/name)==val
    for proof in old["proofs"].values():assert F(proof["bound"])<0 and sha(A/proof["path"])==proof["sha256"]
    assert len(old["proofs"])==17
    bridge=read(H/"audit"/"bridge_receipt.json")
    for p,s in bridge["hashes"].items():assert sha(H/"audit"/p)==s
    sep=read(H/"audit"/"bridge_rows.json");d=read(H/"audit"/"bridge_adversaries.json")
    adv=read(H/"regional"/"adversaries.json");assert len(d)==len(adv)==len(sep)==30
    full=0
    for name,p in d.items():
        w=list(map(F,p["p6"]));assert sum(w)==1 and min(w)>=0
        c=sep[name]["cert"];a,u=map(F,[c["lo"],c["hi"]]);rho=F(p["density_at_p"])
        assert a<=rho<=u and a<u and len(c["y"])==38
        assert sum(x*F(y) for x,y in zip(w,c["y"]))==F(c["expected"])<0
        full+=([a,u]==list(map(F,p["density"])))
        assert all(F(adv[name]["rows"][k]["min"])<0 for k in ("UPT","bern"))
    assert full==16
    ratios=read(H/"global"/"density_split.json")
    lo,hi=ratios["low_type"],ratios["high_type"];s=F(ratios["split"])
    assert F(ratios["observations"][lo]["posterior"])<s<F(ratios["observations"][hi]["posterior"])
    assert F(ratios["low_slack"])<0 and F(ratios["high_slack"])<0
    assert (H/"audit"/"regional_example.json").is_file()
    raw=read(H/"global"/"archival_columns.json")
    assert len(raw["original"]["columns"])==410 and max(map(F,raw["original"]["columns"]))<0
    if (H/"regional"/"refine.json").exists():
        refin=read(H/"regional"/"refine.json")
        assert not any(v["closed"] for v in refin.values()),"new exclusions require proof replay"
    for shard in (0,1):
        p=H/"regional"/f"retarget_{shard}.json"
        if p.exists():assert all(not v["proofs"] for v in read(p).values()),"new exclusions require proof replay"
    certs=sorted((H/"global").glob("cert_*.json"))
    def threshold(path):
        ns=path.stem.split("_");return F(int(ns[-2]),int(ns[-1]))
    native=[];hybrid=[]
    for path in certs:
        packet=read(path); tag=str(threshold(path).numerator)+"_"+str(threshold(path).denominator)
        strengthened=any("theta" in rec for k in ("e2_lin_terms","e2_sos_terms","t3_terms","t4_terms") for rec in packet[k])
        rp=H/"global"/(("hybrid_" if strengthened else "global_reweight_")+tag+"_receipt.json")
        if not rp.exists():continue
        evidence=read(rp)
        if evidence["cert_sha256"]!=sha(path):continue
        columns=list(map(F,evidence["columns"]))
        assert len(columns)==410 and max(columns)==F(evidence["maximum"])<0
        assert packet["rule3_specs"]==read(H/"sources"/"second"/"certificates"/"erdos128_n8_31_1250.json")["rule3_specs"]
        (hybrid if strengthened else native).append(path)
    cert=min(native,key=threshold);b=threshold(cert)
    best=min(hybrid,key=threshold) if hybrid else None
    if args.full:
        env=dict(os.environ,PYTHONDONTWRITEBYTECODE="1",TEMP=str(H/"regional"/"tmp"),TMP=str(H/"regional"/"tmp"))
        jobs=[(H/"sources"/"second"/"verify"/"verify_zero_float.py",cert)]
        if best:jobs.append((H/"global"/"verify_hybrid.py",best))
        for verifier,path in jobs:
            prog=subprocess.run([sys.executable,"-B",str(verifier),str(path)],cwd=H,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=120,check=True)
            assert b"410/410" in prog.stdout and f"beta(G) <= {threshold(path)}".encode() in prog.stdout
        splitter=subprocess.run([sys.executable,"-B",str(H/"audit"/"bridge_verify.py")],cwd=H,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=120,check=True)
        assert b"12300" in splitter.stdout
        subprocess.run([sys.executable,"-B",str(H/"regional"/"check_tv.py")],cwd=H,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=120,check=True)
    robust=read(H/"regional"/"tv_receipt.json")
    assert robust["files"]==30 and F(robust["minimum"])>0 and sha(H/"regional"/"neighborhoods.json")==robust["input_sha256"]
    rec=dict(target="489/20000",universal_target_proved=False,best_native_sos=str(b),best_native_certificate=cert.name,certificate_sha256=sha(cert),
        hybrid_sos=str(threshold(best)) if best else None,hybrid_filename=("cert_hybrid_"+str(threshold(best).numerator)+"_"+str(threshold(best).denominator)+".json") if best else None,hybrid_certificate_sha256=sha(best) if best else None,
        counts=dict(historical_duals=17,open_origins=len(front),open_leaves=sum(map(len,front.values())),archived_witness_files=len(adv),distinct_colored=read(H/"regional"/"summary.json")["distinct"],bridge_type_checks=bridge["checked_columns"],bridge_whole_bands=full),
        inputs={p:sha(H/p) for p in ["regional/frontier.json","regional/adversaries.json","global/density_split.json","audit/bridge_rows.json","audit/regional_example.json","structural/order6_colored.npy","structural/degree_pair_primitives.npz"]},
        variation=dict(files=robust["files"],min_radius=robust["minimum"],origin43_radius=robust["origin43"]),full_replay=args.full,seconds=round(time.monotonic()-begin,3))
    if args.write:(H/"receipt.json").write_text(json.dumps(rec,indent=2),encoding="utf-8")
    print(json.dumps(rec,ensure_ascii=True,indent=2))
if __name__=="__main__":run()
