"""Lean receipts for exact clipped subtrees of historical forest boxes."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import json,sys,subprocess
from forest_direct_cor_trees import BASE,OUT,BLOCK,PACKAGE,LEGACY,ratlist,residual
from forest_direct_cor_delivery import HUB,check_file,digest
from forest_direct_cor_alternates import ALT
from forest_direct_cor_deeper import DEST as DEEP
from forest_direct_cor_smallroot import OUT as SMALL
PREFIX='Main_ForestDirectCorTree'
PILOT=BASE/'build/forest-direct-cor-tree-pilot.json'
CHUNK=6

def render(name,rows):
    ns='SparseHalfSuite.'+name.removeprefix('Main_Forest')
    data='#'.join(ratlist(v for pair in g['box'] for v in pair)+'@'+'|'.join(g['tokens']) for g in rows)
    return ns+'.verified','\n'.join(['import Main_ForestDirectCorTreeDecode','open SparseHalfSuite.Cuts.DirectPanels.Correlated',
        'namespace '+ns,'def tape : String:="'+data+'"',
        f'theorem verified : clipTable tape {len(rows)}=true:=by native_decide','end '+ns,'#print axioms '+ns+'.verified',''])

def bundles(index):
    start=index*CHUNK if index<15 else 15*CHUNK+(index-15)*18
    width=CHUNK if index<15 else 18
    source=SMALL if index==-2 else PILOT if index==-1 else OUT/f'{start:04}.json'
    if not source.exists():return
    if index==-2:
        d=json.loads(source.read_bytes());assert d['package']==digest(PACKAGE)
        rows=[r for r in d['groups'] if r['tokens']]
    elif index==-1:rows=json.loads(source.read_bytes())
    else:
        allpaths=[OUT/f'{k:04}.json' for k in range(start,min((7216+BLOCK-1)//BLOCK,start+width))]
        if not all(p.is_file() for p in allpaths):return
        rows=[]
        for p in allpaths:
            alt=ALT/p.name
            if not alt.exists():return
            d=json.loads(alt.read_bytes());assert d['original']==digest(p)
            rows.extend(r for r in d['groups'] if r['tokens'])
    prefix=PREFIX+('SmallRoot' if index==-2 else 'Pilot' if index==-1 else f'Data{index:03d}')
    out=[];charge=0;number=0
    for g in rows:
        work=sum(2 if s.startswith('n:') else (24+int(s.rsplit(';',1)[1])) if s[:2] in ('p:','c:') else 1 for s in g['tokens'])
        max_work=6800
        if index>=15:
            cost=lambda s: (150+int(s.rsplit(';',1)[1])) if s[:2]=='c:' else (11+int(s.rsplit(';',1)[1])//3) if s[:2]=='p:' else 4 if s[:2]=='n:' else 1
            work=sum(cost(s) for s in g['tokens']);max_work=28500
        if out and charge+work>max_work:
            yield f'{prefix}_{number:03}',out
            number+=1;out=[];charge=0
        out.append(g);charge+=work
    if out:yield f'{prefix}_{number:03}',out

def deeper_bundles(index):
    first=index*40;last=min((7216+BLOCK-1)//BLOCK,first+40)
    paths=[DEEP/f'{v:04}.json' for v in range(first,last)]
    if not paths or not all(p.is_file() for p in paths):return
    total=0;rows=[];num=0
    for p in paths:
        d=json.loads(p.read_bytes());original=OUT/p.name
        assert d['original']==digest(original)
        missing={e for g in json.loads(original.read_bytes())['groups'] if not g['tokens'] for e in g['events']}
        success={e for g in d['groups'] for e in g['events']}
        assert set(d['failed']).isdisjoint(success) and missing==set(d['failed'])|success
        for g in d['groups']:
            cost=lambda s: (150+int(s.rsplit(';',1)[1])) if s[:2]=='c:' else (11+int(s.rsplit(';',1)[1])//3) if s[:2]=='p:' else 4 if s[:2]=='n:' else 1
            ch=sum(cost(t) for t in g['tokens'])
            if rows and total+ch>28500:
                yield f'{PREFIX}Deeper{index:03}_{num:03}',rows
                rows=[];total=0;num+=1
            total+=ch;rows.append(g)
    if rows:yield f'{PREFIX}Deeper{index:03}_{num:03}',rows

def deep_run(start,stop):
    for k in range(start,stop):
        for name,rows in deeper_bundles(k):ensure(name,rows)

def ensure(name,rows):
    decl,src=render(name,rows)
    p=HUB/(name+'.lean')
    if not p.exists() or p.read_bytes()!=src.encode():p.write_bytes(src.encode())
    if (HUB/'receipts'/(name+'.json')).is_file() and check_file(name,rows,render):return
    proc=subprocess.run([sys.executable,'-B',str(HUB/'compile.py'),name],capture_output=True,encoding='utf-8',errors='replace')
    dest=BASE/'build'/'forest-direct-cor-runs';dest.mkdir(exist_ok=True)
    (dest/(name+'.txt')).write_text(proc.stdout+proc.stderr,encoding='utf-8')
    print(name,len(rows),proc.returncode,proc.stdout[:450],flush=True)
    if proc.returncode:raise SystemExit(proc.returncode)
def run(first,stop):
    for k in range(first,stop):
        work=list(bundles(k))
        if not work:raise RuntimeError('No complete source data blocks for '+str(k))
        for name,rows in work:ensure(name,rows)

def coverage():
    originals={e:(tag,box) for e,tag,box in residual() if tag in LEGACY}
    assert len(originals)==7216
    pin=digest(PACKAGE);ordered=list(originals)
    root_events=set(json.loads(SMALL.read_bytes())['events']) if SMALL.is_file() else set()
    if root_events:
        assert len(root_events)==122
        originals.update({e:(tag,box) for e,tag,box in residual() if e in root_events})
    for p in sorted(OUT.glob('*.json')):
        m=int(p.stem);d=json.loads(p.read_bytes())
        assert d['archive']==pin and d['events']==ordered[m*BLOCK:(m+1)*BLOCK]
        assert [e for g in d['groups'] for e in g['events']]==d['events']
    modules={};matched={};boxes=terminals=0
    for i in [-2,*range(44),*range(200,216),-1]:
        collection=deeper_bundles(i-200) if i>=200 else bundles(i)
        for name,rows in collection:
            decl=check_file(name,rows,render)
            if not decl:continue
            modules[name]=decl
            for g in rows:
                new=False
                for event,tag in zip(g['events'],g['tags'],strict=True):
                    if event in matched:
                        assert i==-1 or event in root_events
                        continue
                    assert event in originals and originals[event][0]==tag
                    assert all(F(l)<=a<=b<=F(u) for (a,b),(l,u) in zip(originals[event][1],g['box'],strict=True))
                    matched[event]=name;new=True
                if new:boxes+=1;terminals+=sum(t[0]!='s' for t in g['tokens'])
    return dict(leaves=len(matched),boxes=boxes,terminals=terminals,events=sorted(matched),modules=modules)
if __name__=='__main__':
    if sys.argv[1]=='verify':
        out=coverage();p=BASE/'build/forest-direct-cor-tree-coverage.json'
        p.write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8');print(out['leaves'],out['terminals'],len(out['modules']))
    elif sys.argv[1]=='deep':deep_run(*map(int,sys.argv[2:]))
    else:run(*map(int,sys.argv[1:]))
