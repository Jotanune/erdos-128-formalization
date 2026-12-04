"""Apply archived joint rows only to the boxes still open after the depth-18 replay."""
import json,sys,time
from pathlib import Path
from hashlib import sha256
from forest_direct_cor_trees import BASE,OUT,bind,cuts,cheap,F,search
from forest_direct_cor_deeper import DEST
from forest_direct_cor_rescue_search import rescue
from forest_direct_cor_joint_rescue import attempt
RES=BASE/'build/forest-direct-cor-joint-repairs'
def run(first,last):
    RES.mkdir(exist_ok=True)
    for p in sorted(DEST.glob('*.json')):
        if not first<=int(p.stem)<last:continue
        d=json.loads(p.read_bytes())
        if not d['failed']:continue
        parent=json.loads((OUT/p.name).read_bytes())
        for g in parent['groups']:
            if not set(d['failed']).intersection(g['events']):continue
            e=g['events'][0];path=RES/f'{e:06}.json'
            if path.exists():continue
            b=tuple(tuple(map(F,ab)) for ab in g['box'])
            start=time.monotonic();memo=[]
            src,proof,st=attempt(b,3)
            if proof:memo.append(dict(source=src,record=proof));tree=['j0']
            else:tree=rescue(b,20,[2400],memo)
            if tree:
                ids=sorted({int(t[1:]) for t in tree if t.startswith('j')})
                mp={k:i for i,k in enumerate(ids)}
                tree=['j'+str(mp[int(t[1:])]) if t.startswith('j') else t for t in tree]
                memo=[memo[i] for i in ids]
            else:memo=[]
            g.update(joint=memo,tokens=tree,seconds=round(time.monotonic()-start,3),source_block=p.name,source_sha256=sha256(p.read_bytes()).hexdigest())
            path.write_bytes((json.dumps(g,default=str,separators=(',',':'))+'\n').encode())
            print(e,len(tree or []),len(memo),g['seconds'],flush=True)
if __name__=='__main__':bind(int(sys.argv[1]));run(*map(int,sys.argv[2:]))
