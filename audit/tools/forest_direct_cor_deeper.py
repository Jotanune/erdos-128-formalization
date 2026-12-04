"""Retry only failed historical subtrees with a strictly larger subdivision budget."""
from forest_direct_cor_trees import BASE,OUT,bind,encode,F
from forest_direct_cor_alternates import conversion
from hashlib import sha256
import json,sys,time
DEST=BASE/'build/forest-direct-cor-tree-repairs'
def process(path):
    dest=DEST/path.name
    raw=path.read_bytes();pin=sha256(raw).hexdigest()
    if dest.exists():
        assert json.loads(dest.read_bytes())['original']==pin
        return
    data=json.loads(raw);groups=[];failed=[];start=time.monotonic()
    for r in data['groups']:
        if r['tokens']:continue
        assert len(r['events'])==1 and len(r['tags'])==1
        e=r['events'][0]
        b=tuple(tuple(map(F,ab)) for ab in r['box'])
        a=encode([(e,r['tags'][0],b)],18,1600)
        if a['tokens']:
            groups.append(conversion(a))
        else:failed.append(e)
    dest.write_text(json.dumps(dict(original=pin,groups=groups,failed=failed),default=str,separators=(',',':'))+'\n',encoding='utf-8')
    if groups or failed:print(path.stem,len(groups),len(failed),round(time.monotonic()-start,2),flush=True)
def main():
    DEST.mkdir(exist_ok=True)
    for p in sorted(OUT.glob('*.json')):process(p)
if __name__=='__main__':bind(int(sys.argv[1]));main()
