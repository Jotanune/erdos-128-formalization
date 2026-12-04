"""Replay complete bands of direct leaves; receipts count only historically identified cells."""
from fractions import Fraction as F
from hashlib import sha256
import json,re,subprocess,sys,time
from pathlib import Path
from forest_direct_cor_tables import loadblock,pack,batches,render
from forest_direct_cor_batches import BASE,DIR,SIZE
from forest_direct_correlated import PACKAGE,remaining
from forest_direct_cor_empty import OUT as EMPTY
HUB=BASE/'lean_suite'
PREFIX="Main_ForestDirectCor"
def digest(p):return sha256(p.read_bytes()).hexdigest()

def packet(name,group):
    ns='SparseHalfSuite.'+name.removeprefix('Main_Forest')
    data="|".join(pack({'box':g['region'],'witness':g['proof']}) for g in group)
    line='\n'.join(['import Main_ForestDirectCorComplete','open SparseHalfSuite.Cuts.DirectPanels.Correlated',
      'namespace '+ns,'def tape : String:="'+data+'"',
      f'theorem verified : finalTable tape {len(group)}=true:=by native_decide','end '+ns,'#print axioms '+ns+'.verified',''])
    return ns+'.verified',line

def bundles(kind,index):
    # Groups of four archived candidate blocks are independent. The first
    # conventional block was already checked by the timing benchmark.
    start=1+index*4 if kind=='Regular' else index*142
    width=4 if kind=='Regular' else 142
    end=min(142,start+width)
    target=DIR if kind=='Regular' else EMPTY
    paths=[target/f"{n:04}.json" for n in range(start,end)]
    if not paths or not all(p.is_file() for p in paths):return
    rows=[]
    for path in paths:
        typed=json.loads(path.read_bytes())
        if kind=='Empty':
            assert typed['block_sha256']==digest(DIR/path.name)
        rows.extend(r for r in typed['groups'] if 'proof' in r)
    k=0;batch=[];charge=0
    for g in rows:
        work=42+g['proof']['n']
        limit=260 if kind=='Regular' and index>=15 else 180
        max_charge=28800 if kind=='Regular' and index>=15 else 18000
        if batch and (len(batch)>=limit or charge+work>max_charge):
            yield f"{PREFIX}{kind}{index:03}_{k:02}",batch
            k+=1;batch=[];charge=0
        batch.append(g);charge+=work
    if batch:yield f"{PREFIX}{kind}{index:03}_{k:02}",batch

def ensure(module,rows):
    decl,src=packet(module,rows)
    file=HUB/(module+'.lean')
    if not file.exists() or file.read_bytes()!=src.encode():file.write_bytes(src.encode())
    rp=HUB/'receipts'/(module+'.json')
    if rp.is_file():
        rec=json.loads(rp.read_bytes())
        if rec['source']==digest(file) and rec['olean']==digest(file.with_suffix('.olean')):return
    cmd=[sys.executable,'-B',str(HUB/'compile.py'),module]
    result=subprocess.run(cmd,capture_output=True,encoding='utf-8',errors='replace')
    path=BASE/'build'/'forest-direct-cor-runs';path.mkdir(exist_ok=True)
    (path/(module+'.txt')).write_text(result.stdout+result.stderr,encoding='utf-8')
    print(module,result.returncode,result.stdout[:90],flush=True)
    if result.returncode:raise SystemExit(result.returncode)

def check_file(module,rows,fn):
    decl,src=fn(module,rows)
    rp=HUB/'receipts'/(module+'.json')
    if not rp.exists():return None
    d=json.loads(rp.read_bytes())
    path=HUB/(module+'.lean')
    assert d['source']==sha256(src.encode()).hexdigest()==digest(path)
    assert d['olean']==digest(path.with_suffix('.olean')) and d['threads']==1 and 0<d['seconds']<d['timeout_seconds']<=60
    assert decl in d['output'] and 'Lean.ofReduceBool' in d['output'] and 'sorryAx' not in d['output']
    return decl

def coverage():
    originals={e:b for e,b,_ in remaining()}; ordered=list(originals)
    pins={p.name:digest(p) for p in (PACKAGE,Path(__file__).with_name('forest_direct_cor_batches.py'),Path(__file__).with_name('forest_direct_correlated.py'))}
    for path in DIR.glob('*.json'):
        i=int(path.stem);block=json.loads(path.read_bytes())
        assert block['sources']==pins and block['events']==ordered[i*SIZE:(i+1)*SIZE]
        assert [e for g in block['groups'] for e in g['events']]==block['events']
    modules={};matched={};boxes=panels=0
    def add(name,rows,renderer):
        nonlocal boxes,panels
        decl=check_file(name,rows,renderer)
        if not decl:return
        modules[name]=decl
        for g in rows:
            hh=[tuple(map(F,a)) for a in g['region']]
            for e in g['events']:
                assert e in originals and e not in matched
                assert len(hh)==len(originals[e])==4 and all(l<=a<=b<=u for (l,u),(a,b) in zip(hh,originals[e],strict=True))
                matched[e]=name
            boxes+=1;panels+=g['proof']['n']
    for name,rows in batches(0):add(name,rows,render)
    for kind,nb in [('Regular',36),('Empty',9)]:
        for i in range(nb):
            for name,rows in bundles(kind,i):add(name,rows,packet)
    if not any(n.startswith(PREFIX+'Block000_00') for n in modules):
        n=1;add(PREFIX+'Pilot1',loadblock(0)[:n],render)
    return dict(leaves=len(matched),boxes=boxes,panels=panels,events=sorted(matched),modules=modules)

def run(kind,start,stop):
    for i in range(start,stop):
        work=list(bundles(kind,i))
        if not work and kind=='Regular':raise RuntimeError('Missing candidate blocks '+str(i))
        for name,rows in work:ensure(name,rows)

if __name__=='__main__':
    if sys.argv[1]=='verify':
        out=coverage();path=BASE/'build/forest-direct-cor-coverage.json'
        path.write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
        print(out['leaves'],out['boxes'],len(out['modules']))
    else:run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
