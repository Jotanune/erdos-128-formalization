"""Close precisely the 588 historical identifiers left after the shared direct stripes."""
import json,sys,time
from collections import defaultdict
from hashlib import sha256
from forest_direct_cor_trees import BASE,LEGACY,F,bind,residual,search
from forest_direct_cor_stripes import STRIPES
from forest_direct_cor_smallroot import OUT as SMALL
from forest_direct_cor_rescue_search import rescue
from forest_direct_cor_joint_rescue import attempt
TAIL=BASE/'build/forest-direct-cor-tail'
def families():
    files=sorted(STRIPES.glob('*.json'))
    assert len(files)==207
    done={e for f in files for g in json.loads(f.read_bytes())['groups'] for e in g['events']}
    done.update(json.loads(SMALL.read_bytes())['events'])
    by=defaultdict(list)
    for e,t,b in residual():
        if t in LEGACY and e not in done:by[b[1:]].append((b[0],e,t))
    assert sum(len(v) for v in by.values())==588
    return sorted(((key,sorted(rows)) for key,rows in by.items()),key=lambda r:(-len(r[1]),r[0]))
def attempt_group(key,rows):
    b=((min(v[0][0] for v in rows),max(v[0][1] for v in rows)),)+key
    ids=[v[1] for v in rows];tags=[v[2] for v in rows]
    if len(rows)>1:
        gaps=[rows[i+1][0][0]-rows[i][0][1] for i in range(len(rows)-1)]
        k=max(range(len(gaps)),key=gaps.__getitem__)+1
        if gaps[k-1]>F(2,1000):
            yield from attempt_group(key,rows[:k]);yield from attempt_group(key,rows[k:]);return
    start=time.monotonic();memo=[]
    t=search(b,18,[190])
    if not t:
        ref,proof,st=attempt(b,3)
        if proof:t=['j0'];memo=[dict(source=ref,record=proof)]
    if not t:t=rescue(b,20,[420 if len(rows)>1 else 1800],memo)
    if t:
        used=sorted({int(s[1:]) for s in t if s.startswith('j')});remap={k:j for j,k in enumerate(used)}
        t=['j'+str(remap[int(s[1:])]) if s.startswith('j') else s for s in t]
        memo=[memo[k] for k in used]
        yield dict(events=ids,tags=tags,box=b,tokens=t,joint=memo,seconds=round(time.monotonic()-start,2));return
    if len(rows)>1:
        k=len(rows)//2
        yield from attempt_group(key,rows[:k]);yield from attempt_group(key,rows[k:])
    else:yield dict(events=ids,tags=tags,box=b,tokens=None,joint=[])
def run(lo,hi):
    TAIL.mkdir(exist_ok=True)
    data=families()
    for i,(key,rows) in enumerate(data):
        if not lo<=i<hi:continue
        p=TAIL/f'{i:04}.json'
        if p.exists():continue
        d=list(attempt_group(key,rows));total=sum(len(g['events']) for g in d if g['tokens'])
        p.write_text(json.dumps(dict(source=[a[1] for a in rows],groups=d),default=str,separators=(',',':'))+'\n',encoding='utf-8')
        print(i,len(rows),total,[(len(g['tokens'] or []),len(g['joint'])) for g in d],flush=True)
if __name__=='__main__':bind(int(sys.argv[1]));run(*map(int,sys.argv[2:]))
