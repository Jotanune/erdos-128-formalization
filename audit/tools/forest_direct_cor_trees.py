"""Candidate trees for physical density clipping followed by midpoint refinements.

This process writes numerical data only. Trees enter the count after Lean has
decoded and checked all leaves, including their clipped coordinates.
"""
import json,sys,time
from pathlib import Path
from hashlib import sha256
from fractions import Fraction as F
from collections import Counter
from forest_direct_cor_legacy import cheap,LEGACY
from forest_direct_correlated import candidate,BASE,PACKAGE,LOW,T,I,psi
from forest_direct_certificates import witness as rectangular
from forest_direct_cor_empty import witness as tangent
from forest_direct_subdivision import cuts,residual
from forest_neighbour_boxes import field
from forest_neighbour_tables import compact
from forest_direct_packed import pack
from forest_efficiency_worker import bind

OUT=BASE/'build/forest-direct-cor-legacy-blocks'
BLOCK=12
def ratlist(values):return ','.join(map(str,values))
def panel(code,b,r):return code+':'+pack({'box':b,'witness':r}).split(';',1)[1]

def terminal(b):
    (xl,xh),(zl,zh),(il,ih),(ll,lh)=b
    jl=4*LOW*(1-xh)**2
    jh=min(I,I+psi(xh)-LOW)
    bottom=min((1-z)*jl+z*jh for z in (zl,zh))
    if max(il,LOW+bottom-psi(xl))>ih:return 'o'
    f=field(b,budget=True,threshold_band=(LOW,T))
    if f and f[0] in (1,3):return 'n:'+ratlist(compact(f[1]))
    if xl<F(3,8):
        r=rectangular(b)
        return panel('p',b,r) if r else None
    kind,r=candidate(b)
    if kind in ('empty_parabola','empty_range'):
        r=tangent(b)
    return panel('c',b,r) if r else None

def search(box,depth,remaining):
    b=cheap(box)
    if b is None:return ['v']
    t=terminal(b)
    if t is not None:return [t]
    if not depth or remaining[0]<=0:return None
    remaining[0]-=1
    k=max(range(4),key=lambda j:(b[j][1]-b[j][0])*(8,F(1,2),35,1)[j])
    l,r=cuts(b,k)
    left=search(l,depth-1,remaining)
    if not left:return None
    right=search(r,depth-1,remaining)
    if right:return left+right+['s'+str(k)]

def encode(group,depth,budget):
    pairs=[tuple(pair) for pair in group]
    b=tuple((min(v[2][k][0] for v in pairs),max(v[2][k][1] for v in pairs)) for k in range(4))
    t=search(b,depth,[budget])
    return dict(events=[v[0] for v in pairs],tags=[v[1] for v in pairs],box=b,tokens=t)

def packgroups(rows,depth,budget):
    # A failed hull is discarded and each of its two halves is tested anew.
    # Shared parent boxes are useful only where the tree is comparably cheap.
    trial=encode(rows,min(depth,7),min(budget,12)) if len(rows)>1 else encode(rows,depth,budget)
    if trial['tokens'] is not None or len(rows)==1:yield trial
    else:
        mid=len(rows)//2
        yield from packgroups(rows[:mid],depth,budget)
        yield from packgroups(rows[mid:],depth,budget)

def pilot():
    src=json.loads((BASE/'build/forest-direct-cor-legacy-pilot.json').read_bytes())['records']
    subset=[];seen=Counter()
    for r in src:
        seen[r['tag']]+=1
        if seen[r['tag']]<=3:subset.append((r['event'],r['tag'],tuple(tuple(map(F,a)) for a in r['box'])))
    groups=[]
    for row in subset:
        rec=encode([row],12,300)
        groups.append(rec)
        print(row[0],len(rec['tokens'] or []),flush=True)
    (BASE/'build/forest-direct-cor-tree-pilot.json').write_text(json.dumps(groups,default=str,separators=(',',':'))+'\n',encoding='utf-8')
def run(first,last):
    OUT.mkdir(exist_ok=True)
    rows=[r for r in residual() if r[1] in LEGACY]
    assert len(rows)==7216 and len(set(r[0] for r in rows))==7216
    pin=sha256(PACKAGE.read_bytes()).hexdigest()
    for k in range(first,min(last,(len(rows)+BLOCK-1)//BLOCK)):
        out=OUT/f'{k:04d}.json'
        chunk=rows[k*BLOCK:(k+1)*BLOCK]
        if out.exists():
            old=json.loads(out.read_bytes());assert old['events']==[v[0] for v in chunk] and old['archive']==pin
            continue
        start=time.monotonic()
        result=[]
        for j in range(0,len(chunk),4):result.extend(packgroups(chunk[j:j+4],12,280))
        covered=sum(len(g['events']) for g in result if g['tokens'])
        sec=time.monotonic()-start
        out.write_text(json.dumps(dict(archive=pin,events=[v[0] for v in chunk],groups=result,seconds=sec),default=str,separators=(',',':'))+'\n',encoding='utf-8')
        print(k,covered,len(chunk),round(sec,2),flush=True)
if __name__=='__main__':
    bind(int(sys.argv[1]))
    if sys.argv[2]=='pilot':pilot()
    else:run(int(sys.argv[2]),int(sys.argv[3]))
