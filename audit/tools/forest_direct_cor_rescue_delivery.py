"""One checked joint book per box, with a second checked geometric lookup."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import sys,json,time,subprocess
from forest_direct_cor_trees import BASE,LEGACY,PACKAGE,ratlist,residual
from forest_direct_cor_rescue_deep import RES
from forest_direct_cor_rescue_groups import HARD
from forest_direct_cor_delivery import HUB,digest
from forest_joint_packed import encode
def source(event):
    if isinstance(event,str) and event.startswith('Group'):
        stem,sub=event.removeprefix('Group').rsplit('_',1)
        p=HARD/(stem+'.json');d=json.loads(p.read_bytes())[int(sub)]
        suffix=event;assert d['tokens'] and len(d['events'])>1
    else:
        event=int(event);p=RES/f'{event:06}.json'
        if not p.exists():p=BASE/'build/forest-direct-cor-rescue'/f'{event:06}.json'
        d=json.loads(p.read_bytes());assert d['tokens'] and d['events']==[event]
        suffix=f'{event:06}'
    name='Main_ForestDirectCorCited'+suffix;ns='SparseHalfSuite.DirectCorCited'+suffix
    records=d['joint'];plain=[(i,r['record']) for i,r in enumerate(records) if 'axes' not in r['record']]
    smooth=[(i,r['record']) for i,r in enumerate(records) if 'axes' in r['record']]
    remap={k:j for j,(k,r) in enumerate(plain+smooth)}
    chain=ratlist(v for pair in d['box'] for v in pair)+'@'+'|'.join('j'+str(remap[int(t[1:])]) if t.startswith('j') else t for t in d['tokens'])
    lines=['import Main_ForestDirectCorLinkedRows','open SparseHalfSuite.Cuts SparseHalfSuite.Cuts.DirectPanels.Correlated','namespace '+ns]
    for key,rs in [('plain',plain),('smooth',smooth)]:
        data='|'.join(encode(r) for _,r in rs)
        lines.append('def '+key+' : String := "'+data+'"')
    lines+=['def chain : String := "'+chain+'"']
    for key,rs in [('plain',plain),('smooth',smooth)]:
        method='native_decide' if rs else 'decide'
        lines.append(f'theorem {key}_ok : verifiedJointBook .{key} {key} {len(rs)}=true:=by {method}')
    lines+=['theorem layout : linkedTest plain smooth chain=true:=by native_decide',
            'theorem verified {b : OuterRecord} {t : LinkedTree} (raw : readLinked chain=some (b,t)) {T : ℚ}',
            '    (lo : bandBottom≤T) (hi : T≤bandTop):MixedBox (T:ℝ) b.box:=',
            f'  linked_row_terminal plain smooth chain {len(plain)} {len(smooth)} plain_ok smooth_ok layout raw lo hi',
            'end '+ns]+['#print axioms '+ns+'.'+k for k in ('plain_ok','smooth_ok','layout','verified')]
    return d,name,ns,'\n'.join(lines)+'\n'
def run(event):
    d,name,ns,src=source(event)
    path=HUB/(name+'.lean')
    if not path.exists() or path.read_bytes()!=src.encode():path.write_bytes(src.encode())
    rp=HUB/'receipts'/(name+'.json')
    if rp.is_file() and json.loads(rp.read_bytes())['source']==digest(path):return
    p=subprocess.run([sys.executable,'-B',str(HUB/'compile.py'),name],capture_output=True,encoding='utf-8',errors='replace')
    dest=BASE/'build'/'forest-direct-cor-runs';dest.mkdir(exist_ok=True)
    (dest/(name+'.txt')).write_text(p.stdout+p.stderr,encoding='utf-8')
    print(name,p.returncode,p.stdout[-950:],flush=True)
    if p.returncode:raise SystemExit(p.returncode)
def coverage():
    source_map={e:(t,r) for e,t,r in residual() if t in LEGACY}
    verified={};decls={}
    for rp in sorted((HUB/'receipts').glob('Main_ForestDirectCorCited*.json')):
        key=rp.stem.split('Cited')[1];r,name,ns,src=source(key);rec=json.loads(rp.read_bytes())
        assert rec['source']==sha256(src.encode()).hexdigest()==digest(HUB/(name+'.lean')) and rec['olean']==digest(HUB/(name+'.olean'))
        assert rec['threads']==1 and 0<rec['seconds']<60 and 'sorryAx' not in rec['output'] and ns+'.verified' in rec['output']
        rect=tuple(tuple(map(F,ab)) for ab in r['box'])
        for event,tag in zip(r['events'],r['tags'],strict=True):
            assert source_map[event][0]==tag and len(rect)==4 and all(l<=a<=v<=h for (l,h),(a,v) in zip(rect,source_map[event][1],strict=True))
            verified.setdefault(event,name)
        decls[name]=ns+'.verified'
    return dict(events=verified,modules=decls)
if __name__=='__main__':
    if sys.argv[1]=='verify':print(len(coverage()['events']))
    else:
        for i in sys.argv[1:]:run(i)
