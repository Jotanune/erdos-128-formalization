#!/usr/bin/env python3
"""Verify the finite one-third supplement and optionally compile it from source."""
import argparse, datetime, hashlib, json, os, re, subprocess, time
from pathlib import Path
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[k]='1'
os.environ['PYTHONDONTWRITEBYTECODE']='1'
started=time.monotonic()
top=Path(__file__).resolve().parent

def require(test,reason):
    if not test:
        raise SystemExit('Verification failed at '+str(reason))

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def save(path,data):
    temp=path.with_suffix('.partial')
    temp.write_bytes((json.dumps(data,ensure_ascii=False,indent=2)+'\n').encode())
    temp.replace(path)

def load(p):
    return json.loads(p.read_bytes())

def readback(output):
    ans={}
    for n,r in re.findall(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",output):
        axes={x.strip() for x in r.split(',') if x.strip()}
        require(axes<={'propext','Classical.choice','Quot.sound'},n+' axioms')
        require(n not in ans,n+' repeated')
        ans[n]=sorted(axes)
    require(not re.search(r'\bsorryAx\b|declaration uses|Lean\.ofReduceBool|(?:warning|error):',output),'axiom report')
    return ans

def key_for(version,source,deps):
    return hashlib.sha256(json.dumps([version,config['mathlib'],source,deps],sort_keys=True).encode()).hexdigest()

parser=argparse.ArgumentParser()
parser.add_argument('--base',type=Path,required=True,help='The 601-module package directory.')
parser.add_argument('--base-build',type=Path,help='Its completed --out directory.')
parser.add_argument('--build',action='store_true',help='Compile the supplement.')
parser.add_argument('--out',type=Path,default=top/'build',help='Separate supplement output directory.')
parser.add_argument('--budget',type=int,default=2500,help='Seconds per resumable batch.')
args=parser.parse_args()
require(1<=args.budget<=2550,'time budget')
base=args.base.resolve()
config=load(top/'inputs.json')
new=config['modules']
old=load(base/'inputs.json')['modules']
archived=load(base/'verification/rebuild.json')
require(config['base_manifest']==sha(base/'SHA256SUMS')=='f070208b36cecbf519296423ffab70f34c548cccff9f1fb251d6e55feb3e60f7','base manifest')
require(config['base_inputs']==sha(base/'inputs.json')=='102637cea1557edf34892bb456f01c2e4fa9a0406f332384c59033ed9341d1e3','base inputs')
require(config['base_records']==sha(base/'verification/rebuild.json')=='08fb7fa2fab08723d905369ab2bf5544009deeba3388429d678798865d920914','base records')
require(config['lean']=='4.21.0' and config['lean_commit_prefix']=='6741444a63ee' and
        config['mathlib']=='308445d7985027f538e281e18df29ca16ede2ba3','pinned versions')
require(len(old)==601 and set(old)==set(archived) and set(old).isdisjoint(new),'base closure')
require(len(new)==35 and config['entry_point']=='ThirdAddendum','supplement closure')

def validate_manifest(parent):
    covered=set()
    for line in (parent/'SHA256SUMS').read_text(encoding='utf-8').splitlines():
        digest,name=line.split('  ',1)
        p=parent/name
        require(not p.is_symlink() and p.resolve().is_relative_to(parent),name)
        require(name not in covered and sha(p)==digest,name+' checksum')
        covered.add(name)
    return covered

files=validate_manifest(top)
validate_manifest(base)
required={'replay.sh','inputs.json','verify.py','README.md','verification/SCOPE.md','verification/observations.json',
          'verification/ThirdAddendum.txt','verification/rebuild.json'}
require(files==required|{'src/'+n+'.lean' for n in new},'closed file list')
for group in ('src','verification'):
    actual={p.relative_to(top).as_posix() for p in (top/group).rglob('*') if p.is_file()}
    require(actual=={n for n in files if n.startswith(group+'/')},group+' inventory')

def closure(modules,root):
    stack=[root]
    seen=set()
    while stack:
        nxt=stack.pop()
        if nxt in modules and nxt not in seen:
            seen.add(nxt)
            stack.extend(modules[nxt]['imports'])
    return seen

require(closure({**old,**new},'ThirdAddendum')==set(old)|set(new),'636-module closure')
checked=set()
for name,entry in old.items():
    raw=(base/entry['path']).read_text(encoding='utf-8-sig')
    deps=[d for row in re.findall(r'^import[ \t]+([^\n]+)',raw,re.M) for d in row.split('--')[0].split()]
    require(deps==entry['imports'] and set(deps).intersection(old)<=checked,name+' base edges')
    require(sha(base/entry['path'])==entry['source']==archived[name]['source'],name+' base source')
    require(not re.search(r'\b(?:sorry|admit|sorryAx|axiom)\b',raw),name+' base assumptions')
    checked.add(name)
expected=load(top/'verification/rebuild.json')
require(list(expected)==list(new),'topological replay')
named={}
for name,entry in new.items():
    src=top/'src'/(name+'.lean')
    raw=src.read_text(encoding='utf-8')
    require(sha(src)==entry['source'],name+' source')
    deps=re.findall(r'^import ([A-Za-z0-9_]+)$',raw,re.M)
    require(deps==entry['imports'] and set(deps)<=checked and len(deps)==raw.count('import '),name+' dependencies')
    require(not re.search(r'\b(?:sorry|admit|sorryAx|axiom|unsafe|partial|native_decide|run_tac|implemented_by)\b|Lean\.ofReduceBool',raw),name+' trust')
    names=re.findall(r'^#print axioms ([^\s]+)$',raw,re.M)
    require(names==entry['observed'] and len(names)==raw.count('#print axioms '),name+' observations')
    statements=re.findall(r'^(?:@\[simp\] )?(?:theorem|lemma)\s+([^\s]+)',raw,re.M)
    if name!='ThirdAddendum':
        require(len(names)==len(statements) and set(names).isdisjoint(named),name+' statement coverage')
    r=expected[name]
    require(r['module']==name and r['source']==entry['source'] and r['ok'] and r['exit']==0,name)
    require(r['threads']==1 and r['timeout']==59 and 0<r['seconds']<60,name+' limits')
    require(config['lean']+',' in r['version'] and config['lean_commit_prefix'] in r['version'],name+' version')
    imports={d:(archived if d in old else expected)[d]['olean'] for d in deps}
    require(imports==r['imports'] and r['key']==key_for(r['version'],entry['source'],imports),name+' imports')
    require(re.fullmatch(r'[0-9a-f]{64}',r['olean']),name+' object')
    results=readback(r['output'])
    require(list(results)==names,name+' observed axiom output')
    if name=='ThirdAddendum':
        require(names==config['roots'] and len(names)==9,'principal declarations')
        require(all(named[d]==results[d] for d in names),name+' repeated axiom lists')
        require((top/'verification/ThirdAddendum.txt').read_bytes()==r['output'].encode(),name+' transcript')
    named.update(results)
    checked.add(name)
require(len(named)==config['proofs']==153 and named==load(top/'verification/observations.json'),'153 named declarations')
print('Source closure and archival receipts checked. Base 601. Supplement 35. Distinct local declarations 153.',flush=True)

if not args.build:
    raise SystemExit(0)
require(args.base_build is not None,'--base-build required with --build')
folder=args.base_build.resolve()
directory=args.out.resolve()
require(not directory.is_relative_to(folder) and not folder.is_relative_to(directory),'separate outputs')
require(directory!=top and directory!=base,'provide an output subdirectory or a separate folder')
lean=os.environ.get('LEAN_EXE','lean')
version=subprocess.check_output([lean,'--version'],text=True,timeout=10).strip()
require(config['lean']+',' in version and config['lean_commit_prefix'] in version,version)
print(version,flush=True)
paths=os.environ.get('MATHLIB_PATH','')
require(paths,'MATHLIB_PATH must point to the pinned Mathlib and dependencies')
prior=folder/'objects'
receipts=folder/'receipts'
result=directory/'objects'
notes=directory/'receipts'
for path in (result,notes):
    path.mkdir(parents=True,exist_ok=True)
os.environ['LEAN_PATH']=str(result)+os.pathsep+str(prior)+os.pathsep+paths
indices={}
for name,source in old.items():
    record=load(receipts/(name+'.json'))
    require(record['module']==name and record['version']==version and record['ok'] and record['exit']==0,name)
    deps={k:indices[k] for k in source['imports'] if k in old}
    require(record['source']==source['source']==sha(base/source['path']),name+' source')
    require(record['threads']==1 and record['timeout']==59 and record['seconds']<60,name+' limits')
    require(record['imports']==deps and record['key']==key_for(version,source['source'],deps),name+' inputs')
    value=sha(prior/(name+'.olean'))
    require(value==record['olean']==archived[name]['olean'],name+' base object')
    indices[name]=value
print('Base objects, sources and receipts checked:',len(indices),flush=True)
for j,(name,src) in enumerate(new.items(),1):
    deps={n:indices[n] for n in src['imports']}
    key=key_for(version,src['source'],deps)
    dst=result/(name+'.olean')
    path=notes/(name+'.json')
    live=top/'src'/(name+'.lean')
    require(sha(live)==src['source'],name+' source')
    if dst.exists() and path.exists():
        r=load(path)
        if r.get('key')==key and r.get('ok') and r.get('olean')==sha(dst):
            require(list(readback(r['output']))==src['observed'],name+' cached observations')
            require(r['version']==version and r['module']==name and r['source']==src['source'] and
                    r['imports']==deps and r['threads']==1 and r['timeout']==59 and r['seconds']<60 and
                    r['exit']==0 and r['output']==expected[name]['output'] and r['olean']==expected[name]['olean'],
                    name+' cached clean replay')
            indices[name]=r['olean']
            continue
    if time.monotonic()-started>args.budget:
        print('Saved through',j-1,'of',len(new),'. Repeat the command to continue.',flush=True)
        raise SystemExit(75)
    command=[lean,'-j','1','-s65536','-DwarningAsError=true','-o',str(dst),str(live.relative_to(top))]
    stamp=datetime.datetime.now(datetime.timezone.utc).isoformat()
    start=time.perf_counter()
    try:
        job=subprocess.run(command,cwd=top,capture_output=True,timeout=59)
        code,output=job.returncode,(job.stdout+job.stderr).decode('utf-8',errors='replace')
    except subprocess.TimeoutExpired as e:
        code,output=124,((e.stdout or b'')+(e.stderr or b'')).decode('utf-8',errors='replace')+'\nTimeout after 59 seconds'
    elapsed=time.perf_counter()-start
    ok=(code==0 and sha(live)==src['source'] and elapsed<60)
    data={'module':name,'version':version,'key':key,'utc':stamp,'source':src['source'],
          'imports':deps,'ok':ok,'olean':sha(dst) if ok else None,'seconds':round(elapsed,6),
          'threads':1,'timeout':59,'exit':code,'output':output}
    save(path,data)
    if not ok:
        print(output,flush=True)
        raise SystemExit(1)
    require(list(readback(output))==src['observed'],name+' observations')
    require(data['olean']==expected[name]['olean'] and output==expected[name]['output'],
            name+' exact clean replay')
    indices[name]=data['olean']
    print(j,name,data['seconds'],flush=True)
print('Supplement replay complete:',len(new),flush=True)
