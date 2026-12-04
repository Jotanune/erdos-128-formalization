"""Link all available native polynomial rows to their complete archived parent boxes."""
import sys,json,subprocess
from hashlib import sha256
from pathlib import Path
from fractions import Fraction as F
from forest_direct_cor_trees import BASE,LEGACY,ratlist,residual
from forest_direct_cor_delivery import HUB,digest
from forest_direct_cor_joint_shelf import validate,packet

def groups():
    records,trees=validate()
    # Grouping by method enables the exact rectangular cases independently of
    # the larger collection of centered evaluations.
    def rank(t):
        req={int(v[1:]) for v in t['tokens'] if v.startswith('j')}
        return any(records[k]['kind']=='Smooth' for k in req),-F(len(t['events']),len(req)),-len(t['events']),t['events'][0]
    ordered=sorted(trees,key=rank)
    result=[];batch=[];is_smooth=None
    for g in ordered:
        smooth=any(records[int(v[1:])]['kind']=='Smooth' for v in g['tokens'] if v.startswith('j'))
        if batch and (smooth!=is_smooth or len(batch)>=20):
            result.append(batch);batch=[]
        batch.append(g);is_smooth=smooth
    if batch:result.append(batch)
    return records,result

def vector_map(records,allrows):
    from forest_direct_cor_vector_books import order,checked
    return checked(records,order(records,allrows))[0]

def produce(index,records,rows,known=None):
    required=sorted({int(t[1:]) for g in rows for t in g['tokens'] if t.startswith('j')})
    if any(records[k]['kind']=='Smooth' for k in required) and known is None:
        _,layouts=groups();known=vector_map(records,layouts)
    mdls=[];names=[]
    for k in required:
        if records[k]['kind']=='Smooth':
            if k not in known:return
            m,ns,slot=known[k]
            mdls.append(m);names.append(f'(Array.extract {ns}.shelf {slot} {slot+1})')
            continue
        m,ns,src=packet('Plain',[records[k]])
        p=HUB/'receipts'/(m+'.json')
        if not p.exists():return
        d=json.loads(p.read_bytes())
        assert d['source']==sha256(src.encode()).hexdigest()==digest(HUB/(m+'.lean')) and d['olean']==digest(HUB/(m+'.olean'))
        assert ns+'.verified' in d['output'] and d['threads']==1 and d['seconds']<60
        mdls.append(m);names.append(ns+'.shelf')
    mdls=list(dict.fromkeys(mdls))
    numbers={n:i for i,n in enumerate(required)}
    tape='#'.join(ratlist(v for pair in g['box'] for v in pair)+'@'+'|'.join('j'+str(numbers[int(t[1:])]) if t.startswith('j') else t for t in g['tokens']) for g in rows)
    name=f'Main_ForestDirectCorLayout{index:03d}';ns='SparseHalfSuite.'+name.removeprefix('Main_Forest')
    src='\n'.join(['import '+m for m in mdls]+['open SparseHalfSuite.Cuts SparseHalfSuite.Cuts.DirectPanels.Correlated',
        'namespace '+ns,'def bank := '+' ++ '.join(names),'def tape : String := "'+tape+'"',
        f'theorem verified : linkedLayout (shelfRegions bank) tape {len(rows)}=true:=by native_decide',
        f'def shelf:=linkedShelf bank tape {len(rows)} verified','end '+ns,'#print axioms '+ns+'.verified',''])
    return name,ns,src

def accepted(index,records,rows,known=None):
    d=produce(index,records,rows,known)
    if not d:return
    name,ns,src=d;rp=HUB/'receipts'/(name+'.json')
    if not rp.exists():return
    rec=json.loads(rp.read_bytes());assert rec['source']==sha256(src.encode()).hexdigest()==digest(HUB/(name+'.lean'))
    assert rec['olean']==digest(HUB/(name+'.olean')) and rec['seconds']<60 and rec['threads']==1
    assert ns+'.verified' in rec['output'] and 'Lean.ofReduceBool' in rec['output']
    return name,ns,rec
def run():
    data,allrows=groups()
    return emit_available(data,allrows)
def emit_available(data,allrows):
    known=vector_map(data,allrows)
    for i,rs in enumerate(allrows):
        p=produce(i,data,rs,known)
        if not p or accepted(i,data,rs,known):continue
        name,ns,src=p;(HUB/(name+'.lean')).write_bytes(src.encode())
        r=subprocess.run([sys.executable,'-B',str(HUB/'compile.py'),name],capture_output=True,encoding='utf-8',errors='replace')
        print(name,r.returncode,r.stdout[-180:],flush=True)
        if r.returncode:return r.returncode
    return 0
if __name__=='__main__':raise SystemExit(run())
