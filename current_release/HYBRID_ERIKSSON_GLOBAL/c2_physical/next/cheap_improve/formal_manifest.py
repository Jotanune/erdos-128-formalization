"""Verify the stored Lean source/object hashes and emit a portable manifest."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[v]="1"
import hashlib,json
from pathlib import Path
here=Path(__file__).resolve().parent
sha=lambda f: hashlib.sha256(f.read_bytes()).hexdigest()
records={}
for receipt in sorted(here.glob("*_receipt.json")):
    d=json.loads(receipt.read_text(encoding="utf-8-sig"))
    if d.get("toolchain")!="4.21.0":continue
    mod=receipt.name.removesuffix("_receipt.json")
    assert d["source"]==sha(here/(mod+".lean")) and d["object"]==sha(here/(mod+".olean"))
    assert d["seconds"]<57 and "sorryAx" not in d["diagnostics"] and "error:" not in d["diagnostics"]
    records[mod]={"source":d["source"],"object":d["object"],"diagnostics":d["diagnostics"].splitlines()}
out={"toolchain":"4.21.0","math_freeze_sha256":sha(here/"freeze_2397.json"),"modules":records}
out_file=here/"formal_modules.json"
out_file.write_text(json.dumps(out,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
print(len(records),sha(out_file))

