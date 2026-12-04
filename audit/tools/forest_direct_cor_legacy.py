"""Test the current direct reader on residual mechanisms, before attempting refinements."""
import json,sys
from collections import Counter
from fractions import Fraction as F
from forest_direct_correlated import candidate,BASE
from forest_direct_subdivision import residual
sys.path.insert(0,str(BASE/'lean_suite'))
from serial_slot import lean_slot
LEGACY={"corte_dos_referencias","minimo_comun","mitad_del_corte","mitad_raiz_por_grado","raiz_por_grado","refinamiento_previo"}

def cheap(box):
    (xl,xh),z,(il,ih),(ll,lh)=box
    ll=max(ll,(F(2486,20000)-ih)/(xh*(1-xh)))
    lh=min(lh,(F(3197,20000)-il)/(xl*(1-xl)))
    return box[:3]+((ll,lh),) if ll<=lh else None

def pilot(stride=96):
    records=[];seen=Counter()
    for e,tag,box in residual():
        if tag not in LEGACY:continue
        ordinal=seen[tag];seen[tag]+=1
        if ordinal%stride:continue
        b=cheap(box)
        if b is None:continue
        codes={}
        for how,r in [('original',box),('density_clamp',b),('clamped_midpoint',tuple(((i+j)/2,(i+j)/2) for i,j in b))]:
            code,row=candidate(r);codes[how]=code
        records.append(dict(event=e,tag=tag,box=box,clamped=b,codes=codes))
    dest=BASE/'build/forest-direct-cor-legacy-pilot.json'
    dest.write_text(json.dumps(dict(stride=stride,totals=seen,records=records),default=str,indent=2)+'\n',encoding='utf-8')
    for s in sorted(seen):
        r=[t for t in records if t['tag']==s]
        print(s,len(r),{c:dict(Counter(t['codes'][c] for t in r)) for c in ('original','density_clamp','clamped_midpoint')})
if __name__=='__main__':
    with lean_slot():pilot()
