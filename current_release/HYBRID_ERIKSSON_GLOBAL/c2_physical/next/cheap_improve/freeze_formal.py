"""Verify the theorem dependency closure, local module source/object receipts, and its numerical input."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
import json,re,hashlib
from pathlib import Path
here=Path(__file__).parent.resolve()
digest=lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
standard={"propext","Classical.choice","Quot.sound"}
end="CheapDiscountEndpoint"
closures={};external={}
def visit(mod):
    if mod in closures:return
    src=here/(mod+".lean")
    obj=here/(mod+".olean")
    receipt=json.loads((here/(mod+"_receipt.json")).read_text())
    assert receipt["toolchain"]=="4.21.0" and receipt["source"]==digest(src) and receipt["object"]==digest(obj)
    assert 0<receipt["seconds"]<57
    txt=src.read_text(encoding="utf-8-sig");assert not re.search(r"\b(sorry|admit|native_decide|axiom)\b",txt)
    for line in receipt["diagnostics"].splitlines():
        if "depends on axioms:" in line:
            assert set(re.search(r"\[([^]]*)\]",line).group(1).split(", "))<=standard
    imports=re.findall(r"^import ([\w.]+)$",txt,re.M)
    closures[mod]={"source":receipt["source"],"object":receipt["object"],"imports":imports}
    for ref in imports:
        if (here/(ref+".lean")).is_file():visit(ref)
        else:
            for d in [here/"../../../margin/closure489",here/"../../../../arxiv_suite_v2/lean_suite"]:
                p=d/(ref+".lean")
                if p.is_file():
                    external[ref]={"source":digest(p),"directory":"margin/closure489" if d.name=="closure489" else "arxiv_suite_v2/lean_suite"}
                    break
            else:raise ValueError("unresolved direct source "+ref)
visit(end)
t=json.loads((here/"mesh_modules.json").read_text())
assert set(t)<=set(closures)
data=json.loads((here/"lean_mesh_data.json").read_text())
assert len(data["leaves"])==226
cost=sum(c["witness"] is not None for c in data["leaves"])
s=(here/"CheapDiscountEndpoint.lean").read_text(encoding="utf-8-sig")
assert "beta (matrixOf E) w < (2397/100000:ℝ)" in s
r=json.loads((here/"CheapDiscountEndpoint_receipt.json").read_text())
assert "CheapDiscount.inexpensive_cut_bound" in r["diagnostics"]
out={"theorem":"CheapDiscount.inexpensive_cut_bound","toolchain":"4.21.0","goal":"finite triangle-free weighted graph, internal cost of some cut <= 1/25 implies beta < 2397/100000","coverage":{"price":cost,"empty":226-cost},"diagnostics":r["diagnostics"],"olean_root":r["object"],"root_sha256":r["source"],"input_sha256":digest(here/"lean_mesh_data.json"),"math_freeze_sha256":digest(here/"freeze_2397.json"),"sources":dict(sorted(closures.items())),"direct_external_sources":dict(sorted(external.items()))}
f=here/"cheap_formal_freeze.json"
f.write_text(json.dumps(out,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
print("kernel modules",len(closures),"certified",cost,"empty",226-cost,"receipt",digest(f))

