"""Adaptive, disjoint books for the 69 centered records, preserving each decoded box."""
import json,re,sys
from hashlib import sha256
from forest_direct_cor_delivery import BASE,HUB,digest
from forest_direct_cor_native import OWN,SHARED,run
from forest_joint_packed import encode
PREFIX='Main_ForestDirectCorVector'
MANIFEST=SHARED/'vector-native.json'
PAT=re.compile(PREFIX+r'(\d{3})_(\d{3})')

def order(records,layouts):
    ranked=list(dict.fromkeys(int(v[1:]) for batch in layouts for g in batch for v in g['tokens'] if v.startswith('j')))
    ranked=[i for i in ranked if records[i]['kind']=='Smooth']
    assert len(set(ranked))==len(ranked)==sum(r['kind']=='Smooth' for r in records)==69
    return ranked

def packet(records,ranked,a,b):
    assert 0<=a<b<=len(ranked)
    sub=[records[i] for i in ranked[a:b]]
    name=f'{PREFIX}{a:03}_{b:03}';ns='SparseHalfSuite.'+name.removeprefix('Main_Forest')
    data='|'.join(encode(r['record']) for r in sub)
    s='\n'.join(['import Main_ForestVectorTables','import Main_ForestDirectCorFrozenShelf',
       'open SparseHalfSuite.Cuts SparseHalfSuite.Cuts.DirectPanels.Correlated SparseHalfSuite.Cuts.DirectPanels.DegreeTape',
       'namespace '+ns,'def data : String:="'+data+'"',
       f'theorem checked : vectorTable false data {b-a}=true:=by native_decide',
       f'theorem verified : frozenTable false data {b-a}=true:=by simpa only [vector_table_agrees] using checked',
       f'def shelf:=frozenShelf false data {b-a} verified','end '+ns,'#print axioms '+ns+'.checked','#print axioms '+ns+'.verified',''])
    return name,ns,s

def checked(records,ranked):
    info={};times=[]
    for rp in sorted((HUB/'receipts').glob(PREFIX+'*.json')):
        m=PAT.fullmatch(rp.stem);assert m,rp
        a,b=map(int,m.groups());name,ns,src=packet(records,ranked,a,b);rec=json.loads(rp.read_bytes())
        assert rec['module']==name and rec['source']==sha256(src.encode()).hexdigest()==digest(HUB/(name+'.lean'))
        assert rec['olean']==digest(HUB/(name+'.olean')) and 0<rec['seconds']<60 and rec['threads']==1
        assert rec['additional_library_manifest']==digest(MANIFEST)
        assert ns+'.checked' in rec['output'] and ns+'.verified' in rec['output'] and rec['output'].count('Lean.ofReduceBool')==2
        for slot,j in enumerate(ranked[a:b]):
            assert j not in info
            info[j]=(name,ns,slot)
        times.append((b-a,rec['seconds']))
    return info,times

def metadata():
    from forest_direct_cor_layouts import groups
    records,layouts=groups()
    return records,layouts,order(records,layouts)

def seal(cap=16):
    from forest_direct_cor_layouts import emit_available
    from forest_vector_delivery import prepare as check_compiler_inputs
    check_compiler_inputs()
    manifest=json.loads(MANIFEST.read_bytes())
    for file,h in manifest['files'].items():assert h==digest(SHARED/file)
    lib=next(f for f in manifest['files'] if f.startswith('lib') and f.endswith('.so'))
    flags=['--load-dynlib=../joint-native/'+lib,'--plugin=../joint-native/'+lib]
    records,layouts,ranked=metadata()
    failed=set();consecutive=0
    while True:
        done,times=checked(records,ranked)
        left=[k for k,i in enumerate(ranked) if i not in done and k not in failed]
        if not left:break
        start=left[0];stop=start+1
        # The first exposure is a single real record. Later batches use measured
        # wall time less the independently observed import/setup time.
        rate=max((max(t-12,1)/n for n,t in times[-3:]),default=0)
        size=min(cap,max(1,int(28/rate))) if rate else 1
        while stop in left and stop-start<size:stop+=1
        while True:
            name,ns,s=packet(records,ranked,start,stop)
            if run(name,s,flags):consecutive=0;break
            q=OWN/(name+'.log.json');res=json.loads(q.read_bytes())
            assert res['returncode']!=0 and not (HUB/'receipts'/(name+'.json')).exists()
            f=HUB/(name+'.lean');assert f.read_bytes()==s.encode()
            f.replace(OWN/(name+'.unaccepted.txt'))
            recognized=(res['returncode']==124 or 'external timeout' in res['output'] or
                'native_decide' in res['output'] and 'false' in res['output'])
            if not recognized:raise RuntimeError(res['output'])
            if stop-start==1:
                failed.add(start);consecutive+=1
                print('UNACCEPTED',start,records[ranked[start]]['origin'],res['seconds'],flush=True)
                (OWN/'unaccepted-vector-indices.json').write_bytes((json.dumps(sorted(failed))+'\n').encode())
                if (not done and len(failed)==1) or consecutive>=2:raise SystemExit(2)
                break
            stop=start+max(1,(stop-start)//2)
        rc=emit_available(records,layouts)
        if rc:raise SystemExit(rc)
    if failed:
        (OWN/'unaccepted-vector-indices.json').write_bytes((json.dumps(sorted(failed))+'\n').encode())
        raise SystemExit(2)
    print('All 69 centered numerical rows have successful, disjoint Lean books')
if __name__=='__main__':seal(int(sys.argv[1]) if len(sys.argv)>1 else 16)
