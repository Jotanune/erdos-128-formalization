"""Rebuild exactly the transitive proof closure, fail on foreign axioms or timeouts."""
import sys,os,re,json,hashlib,time,subprocess,datetime
from pathlib import Path
D=Path(__file__).resolve().parent
run=Path(os.environ.get('ERDOS_OUTPUT',D)).resolve()
os.chdir(D/'src')
obj=run/'obj'
logs=run/'receipts'
logs.mkdir(parents=True,exist_ok=True)
os.environ['LEAN_PATH']=str(obj)+':'+os.environ['MATHLIB_PATH']
lean=os.environ.get('LEAN_EXE','lean')
ver=subprocess.check_output([lean,'--version'],text=True,timeout=30).strip()
if '4.21.0,' not in ver or '6741444a63ee' not in ver:raise SystemExit(ver)
print(ver)
def sha(x):return hashlib.sha256(x).hexdigest()
def digest(p):
 with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
seen={}
start=time.monotonic()
def build(mod):
 if mod in seen:return seen[mod]
 if not re.fullmatch(r'[\w.]+',mod):raise ValueError(mod)
 rel=Path(*mod.split('.'))
 f=rel.with_suffix('.lean')
 if not f.exists():
  if mod.split('.')[0] in ('Mathlib','Lean','Init','Std','Batteries','Aesop','Qq'):return ver
  raise FileNotFoundError(f)
 raw=f.read_bytes()
 src=raw.decode('utf-8-sig')
 deps={dep:build(dep) for dep in re.findall(r'^(?:public )?import +([\w.]+)',src,re.M)}
 files={x:digest(Path(x)) for x in re.findall(r'(?<!\w)\w+%\s+"(data/[\w/.-]+)"',src)}
 key=sha(json.dumps([ver,sha(raw),deps,files],sort_keys=True).encode())
 out=obj/rel.with_suffix('.olean')
 out.parent.mkdir(exist_ok=True,parents=True)
 log=logs/(mod+'.json')
 if out.exists() and log.exists():
  old=json.loads(log.read_bytes())
  if old.get('key')==key and old.get('ok') and old.get('object')==digest(out):
   seen[mod]=key
   return key
 if time.monotonic()-start>2300:print('Resumable time limit reached at',mod);sys.exit(75)
 t=time.perf_counter()
 cmd=[lean,'-s65536','-j','1','-o',str(out),str(f)]
 print('>>>',mod,flush=True)
 try:
  r=subprocess.run(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=59)
  output=r.stdout.decode(errors='replace');code=r.returncode
 except subprocess.TimeoutExpired as e:
  output=(e.stdout or b'').decode(errors='replace')+'\nTimeout after 59 seconds';code=124
 axes=sorted({ax.strip() for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',output) for ax in group.split(',') if ax.strip()})
 ok=code==0 and set(axes)<={'propext','Quot.sound','Classical.choice','Lean.ofReduceBool'} and 'sorryAx' not in output and 'declaration uses' not in output and sha(f.read_bytes())==sha(raw)
 note=dict(module=mod,dependencies=deps,inputs=files,version=ver,source=sha(raw),key=key,object=digest(out) if ok else None,utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),seconds=round(time.perf_counter()-t,5),threads=1,exit=code,ok=ok,output=output,axioms=axes)
 log.write_text(json.dumps(note,indent=2,ensure_ascii=False)+'\n')
 print(mod,round(note['seconds'],2),'s',axes if ok else output[-2800:],flush=True)
 if not ok:sys.exit(1)
 seen[mod]=key;return key
for name in sys.argv[1:]:build(name)
print(len(seen),'modules OK. Requested:',*sys.argv[1:])
