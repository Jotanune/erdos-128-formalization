"""Emit one archive-linked numerical book per group of same-method dual records."""
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
import sys,json
from forest_direct_cor_trees import BASE,LEGACY,residual
from forest_direct_cor_tail import TAIL
from forest_direct_cor_delivery import HUB,digest
from forest_direct_cor_native import run as native
from forest_joint_packed import encode
from forest_joint_panels import PACKAGE,joint_events

def describe():
    recs=[];positions={};trees=[]
    for p in sorted(TAIL.glob('*.json')):
        data=json.loads(p.read_bytes())
        for g in data['groups']:
            if not g['joint']:continue
            local={}
            for i,holder in enumerate(g['joint']):
                entry=holder['record'];data=encode(entry);kind='Smooth' if 'axes' in entry else 'Plain'
                key=(kind,data)
                if key not in positions:
                    positions[key]=len(recs)
                    recs.append(dict(kind=kind,record=entry,origin=holder['source'],key=sha256(data.encode()).hexdigest()))
                local[i]=positions[key]
            trees.append(dict(events=g['events'],tags=g['tags'],box=g['box'],
               tokens=['j'+str(local[int(t[1:])]) if t.startswith('j') else t for t in g['tokens']]))
    return recs,trees

def packet(key,records):
    method=key.lower()
    name='Main_ForestDirectCorJoint'+key+records[0]['key'][:12].upper()
    ns='SparseHalfSuite.'+name.removeprefix('Main_Forest')
    tape='|'.join(encode(r['record']) for r in records)
    n=len(records)
    assert key=='Plain'
    src='\n'.join(['import Main_ForestDirectCorShelves','open SparseHalfSuite.Cuts SparseHalfSuite.Cuts.DirectPanels.Correlated',
       'open SparseHalfSuite.Cuts.DirectPanels.DegreeTape','namespace '+ns,'def data : String:="'+tape+'"',
       f'theorem checked : pricedTable .{method} data {n}=true:=by native_decide',
       f'theorem verified : verifiedJointBook .{method} data {n}=true:=priced_book_ok .{method} (by decide) checked',
       f'def shelf:=jointShelf .{method} data {n} verified','end '+ns,'#print axioms '+ns+'.checked','#print axioms '+ns+'.verified',''])
    return name,ns,src

def singles(kind):
    rows,trees=describe()
    return [(recs,packet(kind,recs)) for r in rows if r['kind']==kind for recs in [[r]]]

def seal(kind,first,last):
    if kind=='Smooth':
        from forest_direct_cor_vector_books import seal as all_centered
        if first!=0 or last<69:raise ValueError('The centered production plan uses adaptive, disjoint books')
        return all_centered()
    for rows,(name,ns,src) in singles(kind)[first:last]:
        if not native(name,src):raise SystemExit(1)

def validate():
    allrows,trees=describe()
    need={r['origin'] for r in allrows}
    origins={e:ev for e,b,ev in joint_events() if e in need}
    assert need==set(origins)
    for r in allrows:
        hist=origins[r['origin']];j=r['record']
        assert hist['coefficients']==j['coefficients'] and hist.get('upper_price',False)==j['fixed']
        assert (r['kind']=='Plain' and 'axes' not in j) or (r['kind']=='Smooth' and j['axes']==[0,1,2])
        scales=[F(j['energy']['base'][k])/F(h) for k,h in zip((5,14),hist['ceilings'])]
        assert scales[0]==scales[1] and scales[0] in (F(1),F(101,100),F(21,20))
    return allrows,trees
def export():
    rows,trees=validate()
    dst=BASE/'build/forest-direct-cor-joint-books.json'
    plans=[dict(events=t['events'],box=t['box'],tags=t['tags'],operators=[
        '@'+rows[int(v[1:])]['key'] if v.startswith('j') else v for v in t['tokens']]) for t in trees]
    data=dict(archive_sha256=digest(PACKAGE),rows=rows,trees=plans)
    dst.write_bytes((json.dumps(data,ensure_ascii=False,separators=(',',':'))+'\n').encode())
    print(dst.name,len(rows),len(trees),digest(dst))
if __name__=='__main__':
    if sys.argv[1]=='export':export()
    elif sys.argv[1]=='verify':print(*(len(v) for v in validate()))
    else:seal(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
