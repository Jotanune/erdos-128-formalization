"""Fresh single-thread Lean replay of all 33 frozen price-sign instances.

Usage (Linux/WSL): python3 tools/replay_signs.py /path/to/lean-4.21.0/bin/lean
This formalizes signs of the supplied tables, not their complete graph semantics.
"""
import hashlib,json,os,re,subprocess,sys,time
from pathlib import Path
BASE=Path(__file__).resolve().parents[1]
ROOT=BASE/'HYBRID_ERIKSSON_GLOBAL/ENTREGA_489/cases_477d20000'
env=dict(os.environ,OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1')
lean=Path(sys.argv[1]).resolve()
env['LEAN_SYSROOT']=str(lean.parents[1])
env['LD_LIBRARY_PATH']=str(lean.parents[1]/'lib/lean')
if len(sys.argv)>2:
    env['LEAN_PATH']=str(Path(sys.argv[2]).resolve())
else:
    env.pop('LEAN_PATH',None)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
version=subprocess.check_output([str(lean),'--version'],env=env,text=True).strip()
if '4.21.0' not in version:raise ValueError(version)
m=json.loads((ROOT/'FREEZE.json').read_bytes())
out=BASE/'audit/lean-sign-replay';out.mkdir(parents=True,exist_ok=True)
records=[]
for mod in m['lean_modules']:
    source=ROOT/'snapshot/ENTREGA_489'/f'{mod}.lean'
    target=out/f'{mod}.olean'
    t=time.perf_counter()
    r=subprocess.run([str(lean),'-j','1','-DwarningAsError=true','-o',str(target),str(source)],env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=60)
    seconds=time.perf_counter()-t
    (out/f'{mod}.log').write_text(r.stdout)
    match=re.search(r'depends on axioms: \[(.*?)\]',r.stdout,re.S)
    axioms={a.strip() for a in match.group(1).split(',') if a.strip()} if match else None
    if r.returncode or axioms is None or not axioms <= {'propext','Quot.sound','Classical.choice'}:
        raise ValueError(f'{mod}: {r.returncode}: {r.stdout}')
    record=dict(module=mod,source_sha256=sha(source),olean_sha256=sha(target),seconds=seconds,threads=1,timeout=60,output=r.stdout)
    (out/f'{mod}.json').write_text(json.dumps(record,indent=2)+'\n')
    records.append(record)
    print(mod,round(seconds,3),flush=True)
report=dict(result='PASS',scope='33 price-sign instances only; graph-to-row connection remains incomplete',lean=version,lean_binary_sha256=sha(lean),modules=records)
(BASE/'audit/lean-sign-replay.json').write_text(json.dumps(report,indent=2)+'\n')
print('PASS: 33 fresh modules, standard axioms only',flush=True)
