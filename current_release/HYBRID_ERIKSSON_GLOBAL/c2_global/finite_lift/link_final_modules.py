from pathlib import Path
import os,json
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
P=Path(__file__).resolve().parent
def edit(path, old, new):
 f=P/path;s=f.read_text(encoding="utf-8")
 if new in s:return
 assert old in s, path
 f.write_text(s.replace(old,new), encoding="utf-8")
edit("kernel_manifest.py",'gramm+ledger+["ExecutableCatalogue243","Integrated243"]','gramm+ledger+["ExecutableCatalogue243"]+json.loads((P/"integration_modules.json").read_bytes())')
edit("run_catalogue_finish.py",'(P/"ledger_modules.json").read_bytes())+["Integrated243"]','(P/"ledger_modules.json").read_bytes())+json.loads((P/"integration_modules.json").read_bytes())')
edit("REPLAY.md","genera el selector con permutación.","genera el selector con permutación y \x60python -B split_integrated.py\x60 distribuye los lemas de ensamblaje en cuatro módulos.")

