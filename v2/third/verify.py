#!/usr/bin/env python3
"""Check the exact tables and the complete source closure. Use --build for Lean."""
from pathlib import Path
import argparse, datetime, hashlib, json, os, re, subprocess, sys, time
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'): os.environ[k]='1'
os.environ['PYTHONDONTWRITEBYTECODE']='1'
base=Path(__file__).resolve().parent
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def require(ok,where):
    if not ok:raise SystemExit('Verification failed at '+str(where))
def new_axioms(s):
    return {x.strip() for xs in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',s) for x in xs.split(',') if x.strip()}
def save(path,data):
    temp=path.with_suffix('.partial')
    temp.write_bytes((json.dumps(data,ensure_ascii=False,indent=2)+'\n').encode())
    temp.replace(path)
parser=argparse.ArgumentParser()
parser.add_argument('--build',action='store_true',help='Compile from the listed sources.')
parser.add_argument('--out',type=Path,default=base/'build',help='Dedicated proof output directory.')
parser.add_argument('--budget',type=int,default=2520,help='Seconds per resumable batch.')
args=parser.parse_args()
require(1<=args.budget<=2550,'batch budget')
started=time.monotonic()
manifest=base/'SHA256SUMS'
require(manifest.is_file(),'missing SHA256SUMS')
listed=set()
for line in manifest.read_text(encoding='utf-8').splitlines():
    digest,name=line.split('  ',1)
    p=base/name
    require(p.resolve().is_relative_to(base) and name not in listed and sha(p)==digest,name)
    listed.add(name)
for name in ('inputs.json','verify.py','README.md','verification/SCOPE.md','tables/check.py'):
    require(name in listed,name)
for folder in ('src','upstream','tables','verification'):
    actual={p.relative_to(base).as_posix() for p in (base/folder).rglob('*') if p.is_file()}
    require(actual=={n for n in listed if n.startswith(folder+'/')},folder+' integrity')
inputs=json.loads((base/'inputs.json').read_bytes())
modules=inputs['modules']
seen=set()
for name,rec in modules.items():
    p=base/rec['path']
    require(p.parent in (base/'src',base/'upstream') and p.name==name+'.lean',name)
    require(sha(p)==rec['source'],name)
    s=p.read_text(encoding='utf-8-sig')
    deps=[]
    for block in re.findall(r'^import[ \t]+([^\n]+)',s,re.M):deps+=block.split('--')[0].split()
    require(deps==rec['imports'],name+' imports')
    for dep in deps:
        require(dep in seen or dep.split('.')[0] in ('Mathlib','Lean','Init','Std','Batteries','Aesop','Qq','Plausible','ImportGraph','ProofWidgets'),dep)
    require(not re.search(r'\b(?:sorry|admit|sorryAx|axiom)\b',s),name+' source obligations')
    require(rec['native']==bool(re.search(r'\bnative_decide\b|Lean.ofReduceBool',s)),name+' reduction')
    if p.parent==base/'src': require(not rec['native'],name)
    seen.add(name)
closure=set()
def visit(name):
    if name not in modules or name in closure:return
    closure.add(name)
    for dep in modules[name]['imports']:visit(dep)
visit(inputs['entry_point'])
require(closure==seen and len(closure)==601,'proof closure')
require(len([r for r in modules.values() if r['path'].startswith('src/')])==66,'new modules')
require(len([r for r in modules.values() if r['native']])==10,'compiled enumeration inventory')
earlier=json.loads((base/'verification/receipts.json').read_bytes())
upstream=json.loads((base/'verification/pinned-imports.json').read_bytes())
require(len(earlier['kernel'])==296 and len(earlier['modules'])==66 and len(upstream)==535,'verification records')
require(inputs['lean']=='4.21.0' and inputs['lean_commit_prefix']=='6741444a63ee' and
        inputs['mathlib']=='308445d7985027f538e281e18df29ca16ede2ba3','pinned versions')
for name,v in modules.items():
    if v['path'].startswith('src/'):
        rec=earlier['modules'][name]
        require(rec['source']==v['source'] and rec['olean']==rec['first_pass_object'],name+' clean replay')
        require(new_axioms(rec['output'])<={'propext','Quot.sound','Classical.choice'},name+' trusted base')
    else:
        require(upstream[name]['source']==v['source'],name+' archived source')
cold=json.loads((base/'verification/rebuild.json').read_bytes())
require(set(cold)==set(modules),'all source builds present')
observed={}
for name,v in modules.items():
    r=cold[name]
    require(r['module']==name and r['source']==v['source'] and r['ok'] and r['exit']==0,name)
    require(r['threads']==1 and r['timeout']==59 and r['seconds']<60,name+' limits')
    require(inputs['lean']+',' in r['version'] and inputs['lean_commit_prefix'] in r['version'],name+' version')
    deps={d:cold[d]['olean'] for d in v['imports'] if d in modules}
    key=hashlib.sha256(json.dumps([r['version'],inputs['mathlib'],v['source'],deps],sort_keys=True).encode()).hexdigest()
    require(key==r['key'] and deps==r['imports'],name+' dependency receipt')
    allowed={'propext','Classical.choice','Quot.sound'}
    new=v['path'].startswith('src/')
    if not new:allowed.add('Lean.ofReduceBool')
    require(set(r['axioms'])==new_axioms(r['output']) and set(r['axioms'])<=allowed,name+' axes')
    require('sorryAx' not in r['output'] and 'declaration uses' not in r['output'],name+' obligations')
    if new:
        require(r['output']==earlier['modules'][name]['output'],name+' cold proof comparison')
        hits=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",r['output'],re.M)
        names=re.findall(r'^#print axioms\s+(\S+)',(base/v['path']).read_text(encoding='utf-8-sig'),re.M)
        require(names==[n for n,_ in hits],name+' printed theorem coverage')
        for n,raw in hits:
            observed[n]=sorted({a.strip() for a in raw.split(',') if a.strip()})
require(observed==earlier['kernel'],'296 distinct theorem results')
print('Source closure verified. New modules:',sum(r['path'].startswith('src/') for r in modules.values()),flush=True)
subprocess.run([sys.executable,'-I','-S','-B',str(base/'tables/check.py')],cwd=base,check=True,timeout=60)
if not args.build:raise SystemExit(0)

out=args.out.resolve()
objects=out/'objects'
receipts=out/'receipts'
for folder in (objects,receipts):folder.mkdir(parents=True,exist_ok=True)
lean=os.environ.get('LEAN_EXE','lean')
version=subprocess.check_output([lean,'--version'],text=True,timeout=10).strip()
require(inputs['lean']+',' in version and inputs['lean_commit_prefix'] in version,version)
print(version,flush=True)
paths=os.environ.get('MATHLIB_PATH',os.environ.get('LEAN_PATH',''))
require(paths,'MATHLIB_PATH or LEAN_PATH pointing only to Mathlib and its packages')
os.environ['LEAN_PATH']=str(objects)+os.pathsep+paths
indices={}
for i,(name,rec) in enumerate(modules.items(),1):
    p=base/rec['path']
    dst=objects/(name+'.olean')
    receipt=receipts/(name+'.json')
    direct={n:indices[n] for n in rec['imports'] if n in indices}
    key=hashlib.sha256(json.dumps([version,inputs['mathlib'],rec['source'],direct],sort_keys=True).encode()).hexdigest()
    if receipt.exists() and dst.exists():
        old=json.loads(receipt.read_bytes())
        if old.get('key')==key and old.get('ok') and sha(dst)==old.get('olean'):
            indices[name]=old['olean']
            continue
    if time.monotonic()-started>args.budget:
        print('Saved through',i-1,'of',len(modules),'. Repeat the command to continue.',flush=True)
        raise SystemExit(75)
    new=rec['path'].startswith('src/')
    work=base if new else p.parent
    cmd=[lean,'-j','1','-s65536']
    if new:cmd+=['-DwarningAsError=true']
    cmd+=['-o',str(dst),str(p.relative_to(work))]
    stamp=datetime.datetime.now(datetime.timezone.utc).isoformat()
    start=time.perf_counter()
    try:
        job=subprocess.run(cmd,cwd=work,capture_output=True,timeout=59)
        code=job.returncode
        log=(job.stdout+job.stderr).decode('utf-8',errors='replace')
    except subprocess.TimeoutExpired as e:
        code=124
        log=((e.stdout or b'')+(e.stderr or b'')).decode('utf-8',errors='replace')+'\nTimeout after 59 seconds'
    elapsed=time.perf_counter()-start
    axes=new_axioms(log)
    whitelist={'propext','Quot.sound','Classical.choice'}
    if not new:whitelist.add('Lean.ofReduceBool')
    accept=(code==0 and sha(p)==rec['source'] and axes<=whitelist and 'sorryAx' not in log and 'declaration uses' not in log)
    data=dict(module=name,version=version,key=key,utc=stamp,source=rec['source'],imports=direct,ok=accept,
              olean=sha(dst) if accept else None,seconds=round(elapsed,6),threads=1,timeout=59,
              output=log,axioms=sorted(axes),exit=code)
    save(receipt,data)
    print(f'{i:3}/{len(modules)}  {name}  {elapsed:.3f}s',flush=True)
    if not accept:
        print(log[-3000:],flush=True)
        raise SystemExit(1)
    indices[name]=data['olean']
print('Rebuilt every dependency of',inputs['entry_point'],flush=True)
