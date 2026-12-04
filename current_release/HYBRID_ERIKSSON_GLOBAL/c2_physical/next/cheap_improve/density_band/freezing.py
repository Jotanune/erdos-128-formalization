from pathlib import Path
import os,json,hashlib
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="1"
p=Path(__file__).parent.resolve()
read=lambda f:hashlib.sha256(f.read_bytes()).hexdigest()
fs=["CENTRAL_BAND_CHAINS.json","SCAN_BAND_REPLAY.md","PHYSICAL_SITE_PRICES.md","PHYSICAL_CAP.md","ANCHORED_BOTH_SIDES.md","ANCHORED_SITE.md","ADMISSIBLE_CUT_RANGE.md","site_physical_controls.json","site_anchored_controls.json","site_anchored_two_sides.json","site_controls_variance_prices.json","freeze_central.py"]
mods=["DensityBandVariance","DensityBandCap","DensityBias","TiltedCheapMoment","DiscountChargeCap","ExtendedCheapGuard","AnchoredCoverageCap","AnchoredCoverageBothSides","JointVariancePrice"]
ff={f:read(p/f) for f in fs}
form={}
for m in mods:
    path=p.parent/(m+"_receipt.json")
    if not path.exists():continue
    rec=json.loads(path.read_text())
    assert rec["source"]==read(p.parent/(m+".lean")) and rec["object"]==read(p.parent/(m+".olean"))
    assert not any(token in rec["diagnostics"] for token in ("sorryAx","error:"))
    form[m]={"source_sha256":rec["source"],"object_sha256":rec["object"],"receipt":read(path)}
f=p/"CENTRAL_BAND_RECEIPT.json"
f.write_text(json.dumps({"sha256":ff,"lean":form,"scope":"physical weighted triangle-free graphs; two exact real-interval reductions; band meshes independently checked in Fraction, not Lean"},indent=2)+"\n")
print("SHA256",read(f),"modules",len(form))

