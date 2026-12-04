"""Encode exact row witnesses with stable, verifiable event attribution."""
import json,re,sys
from hashlib import sha256
from fractions import Fraction as F
from forest_direct_cor_batches import DIR,BASE,SIZE
from forest_direct_correlated import PACKAGE
from forest_direct_packed import pack

def loadblock(index):
    path=DIR/f"{index:04}.json"
    data=json.loads(path.read_bytes())
    flat=[v for g in data['groups'] for v in g['events']]
    assert len(set(flat))==len(flat) and flat==data['events']
    return [g for g in data['groups'] if 'proof' in g]

def render(name,groups):
    ns='SparseHalfSuite.'+name.removeprefix('Main_Forest')
    code="|".join(pack({'box':g['region'],'witness':g['proof']}) for g in groups)
    return ns+'.verified','\n'.join(['import Main_ForestDirectCorFast','open SparseHalfSuite.Cuts.DirectPanels.Correlated',
       'namespace '+ns,'def tape : String:="'+code+'"',
       f'theorem verified : fastTable tape {len(groups)}=true:=by native_decide','end '+ns,'#print axioms '+ns+'.verified',''])

def save(name,groups):
    _ ,code=render(name,groups)
    path=BASE/'lean_suite'/(name+'.lean')
    if not path.exists() or path.read_bytes()!=code.encode():path.write_bytes(code.encode())
def sample(n):
    rows=loadblock(0)
    save('Main_ForestDirectCorPilot'+str(n),rows[:n])
# Stable chunks split only at declared group boundaries.
SIZE_PER_MODULE=48

def batches(block):
    rows=loadblock(block)
    for k in range(0,len(rows),SIZE_PER_MODULE):
        subset=rows[k:k+SIZE_PER_MODULE]
        yield f"Main_ForestDirectCorBlock{block:03}_{k//SIZE_PER_MODULE:02}",subset

def generate(block):
    for name,rows in batches(block):save(name,rows)

def verified():
    from forest_direct_correlated import remaining
    import forest_direct_cor_batches as bincode
    original={e:region for e,region,_ in remaining()}
    base=BASE/'lean_suite'
    stamp={p.name:sha256(p.read_bytes()).hexdigest() for p in (PACKAGE,Path(bincode.__file__),Path(__file__).with_name('forest_direct_correlated.py'))}
    proofs={};taken={};seen=set();groups=panels=0;files={}
    def accepted(name,entries):
        nonlocal groups,panels
        path=base/(name+'.lean')
        receipt=base/'receipts'/(name+'.json')
        if not receipt.is_file():return
        literal,source=render(name,entries)
        raw=json.loads(receipt.read_bytes())
        assert 'error:' not in raw['output'] and literal in raw['output'] and 'sorryAx' not in raw['output']
        assert raw['source']==sha256(source.encode()).hexdigest()==sha256(path.read_bytes()).hexdigest()
        assert raw['olean']==sha256(path.with_suffix('.olean').read_bytes()).hexdigest()
        assert raw['seconds']<60 and raw['threads']==1
        proofs[name]=literal
        for g in entries:
            hull=[tuple(map(F,a)) for a in g['region']]
            for e in g['events']:
                assert e in original and all(u<=a<=b<=v for (u,v),(a,b) in zip(hull,original[e],strict=True))
                assert e not in taken
                taken[e]=name
            groups+=1;panels+=g['proof']['n']
    for path in sorted(DIR.glob('*.json')):
        block=int(path.stem); checksum=sha256(path.read_bytes()).hexdigest(); d=json.loads(path.read_bytes())
        assert d['sources']==stamp and d['events']==list(original)[SIZE*block:SIZE*(block+1)]
        assert not seen.intersection(d['events']);seen.update(d['events'])
        for name,subset in batches(block):accepted(name,subset)
        if block==0:
            pilots=sorted(base.glob('Main_ForestDirectCorPilot*.lean'))
            # A pilot is individually useful until its full batch has been checked.
            for path2 in pilots:
                n=int(path2.stem.split('Pilot')[1]); sample_rows=loadblock(0)[:n]
                if not any(e in taken for g in sample_rows for e in g['events']):accepted(path2.stem,sample_rows)
        files[path.name]=checksum
    return dict(leaves=len(taken),events=sorted(taken),boxes=groups,panels=panels,modules=proofs,blocks=files)

if __name__=='__main__':
    if sys.argv[1]=='block':generate(int(sys.argv[2]))
    elif sys.argv[1]=='verify':
        out=verified()
        (BASE/'build/forest-direct-cor-coverage.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
        print(out['leaves'],out['boxes'],len(out['modules']))
    else:sample(int(sys.argv[1]))
