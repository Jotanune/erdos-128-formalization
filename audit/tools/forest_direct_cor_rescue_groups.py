"""One cited subtree for contiguous hard boxes with the same last three coordinates."""
import json,sys,time
from collections import defaultdict
from forest_direct_cor_trees import BASE,OUT,bind,cuts,cheap,F,search
from forest_direct_cor_deeper import DEST
from forest_direct_cor_rescue_search import rescue
from forest_direct_cor_joint_rescue import attempt
HARD=BASE/'build/forest-direct-cor-joint-stripes'
def groups():
    by=defaultdict(list)
    for dp in sorted(DEST.glob('*.json')):
        d=json.loads(dp.read_bytes())
        if not d['failed']:continue
        remaining=set(d['failed'])
        for r in json.loads((OUT/dp.name).read_bytes())['groups']:
            if not set(r['events']).intersection(remaining):continue
            r['box']=tuple(tuple(map(F,ab)) for ab in r['box'])
            by[r['box'][1:]].append(r)
    return sorted(((key,sorted(rows,key=lambda r:r['box'][0])) for key,rows in by.items()),key=lambda x:-len(x[1]))
def do(rlist):
    b=tuple((min(r['box'][i][0] for r in rlist),max(r['box'][i][1] for r in rlist)) for i in range(4))
    ids=[e for r in rlist for e in r['events']]
    if len(ids)<3:return
    then=time.monotonic();memo=[]
    ref,row,st=attempt(b,3)
    if row:memo=[dict(source=ref,record=row)];tree=['j0']
    else:tree=rescue(b,18,[280],memo)
    if tree:
        ks=sorted({int(t[1:]) for t in tree if t.startswith('j')});remap={k:j for j,k in enumerate(ks)}
        tree=['j'+str(remap[int(t[1:])]) if t.startswith('j') else t for t in tree]
        memo=[memo[k] for k in ks]
        yield dict(events=ids,tags=[r['tags'][0] for r in rlist],box=b,tokens=tree,joint=memo,seconds=round(time.monotonic()-then,2));return
    k=len(rlist)//2
    yield from do(rlist[:k]);yield from do(rlist[k:])
def run(first,last):
    HARD.mkdir(exist_ok=True)
    data=groups()
    for i,(k,rows) in enumerate(data):
        if not first<=i<last or len(rows)<3:continue
        # The id set, rather than a mutable ordinal, names the recovery point.
        name=f'{min(r["events"][0] for r in rows):06}_{len(rows):04}'
        p=HARD/(name+'.json')
        if p.exists():continue
        out=list(do(rows));p.write_text(json.dumps(out,default=str,separators=(',',':'))+'\n',encoding='utf-8')
        print(name,sum(len(r['events']) for r in out),[(len(r['tokens']),len(r['joint'])) for r in out],flush=True)
if __name__=='__main__':bind(int(sys.argv[1]));run(*map(int,sys.argv[2:]))
