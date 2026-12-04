"""Try archived joint rows on entire previously unresolved legacy boxes before splitting."""
import json,sys,time
from collections import Counter
from forest_direct_cor_trees import BASE,OUT,bind,cuts,cheap,F,search,terminal
from forest_direct_cor_joint_rescue import attempt
from forest_joint_packed import encode
from forest_direct_cor_tables import pack
def rescue(box,depth,remaining,memo):
    clipped=cheap(box)
    if clipped is None:return ['v']
    t=terminal(clipped)
    if t:return [t]
    if remaining[0]<=0:return
    remaining[0]-=1
    # Checking a whole box saves the cost of certifying many descendants.
    # Limit expensive dual tries at the wider end of the recursion.
    if depth>=6 or depth<=2 or remaining[0]%5==0:
        ref,proof,st=attempt(clipped,2)
        if proof:
            key=len(memo);memo.append({'source':ref,'record':proof})
            return ['j'+str(key)]
    if not depth:return
    k=max(range(4),key=lambda j:(clipped[j][1]-clipped[j][0])*(8,F(1,2),35,1)[j])
    a,b=cuts(clipped,k)
    l=rescue(a,depth-1,remaining,memo)
    if l:
        r=rescue(b,depth-1,remaining,memo)
        if r:return l+r+['s'+str(k)]
def sample():
    data=[]
    for f in sorted(OUT.glob('*.json')):
        data.extend(r for r in json.loads(f.read_bytes())['groups'] if not r['tokens'])
    rows=[*data[::max(1,len(data)//10)],*data[-1:]][:11]
    dest=BASE/'build/forest-direct-cor-rescue';dest.mkdir(exist_ok=True)
    for r in rows:
        event=r['events'][0]
        path=dest/f'{event:06}.json'
        if path.exists():continue
        region=tuple(tuple(map(F,ab)) for ab in r['box'])
        start=time.monotonic();record=[];checked=[]
        for raw in [region,cheap(region)]:
            if raw is None:continue
            ref,proof,st=attempt(raw,4);checked.append(st)
            if proof:record=[dict(source=ref,record=proof)]
            if record:break
        tree=['j0'] if record else rescue(region,9,[90],record)
        r.update(joint=record,tokens=tree,seconds=round(time.monotonic()-start,3))
        path.write_text(json.dumps(r,default=str,separators=(',',':'))+'\n',encoding='utf-8')
        print(event,len(tree or []),len(record),r['seconds'],flush=True)
if __name__=='__main__':bind(int(sys.argv[1]));sample()
