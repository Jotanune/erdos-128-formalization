"""Run the small root's 122 outstanding events as a priority packet."""
import sys,json,time
from collections import Counter
from hashlib import sha256
from forest_direct_cor_trees import BASE,F,LEGACY,PACKAGE,bind,residual,packgroups,encode
from forest_direct_correlated import remaining
INPUT=BASE/'build/forest-priority-inventory.json'
OUT=BASE/'build/forest-direct-cor-tree-smallroot.json'
def run():
    legacy=[r for r in residual() if r[1] in LEGACY and r[2][0][1]<=F(3,8)]
    direct=[(e,'momentos_directos',b) for e,b,_ in remaining() if b[0][1]<=F(3,8)]
    assert len(legacy)==111 and len(direct)==11
    rows=sorted(legacy+direct,key=lambda r:r[0])
    assert len({r[0] for r in rows})==122
    out=[];start=time.monotonic()
    for pos in range(0,len(rows),4):
        for g in packgroups(rows[pos:pos+4],17,2400):
            if not g['tokens']:print('unresolved',g['events'],flush=True)
            out.append(g)
    OUT.write_text(json.dumps(dict(package=sha256(PACKAGE.read_bytes()).hexdigest(),events=[r[0] for r in rows],groups=out),default=str,separators=(',',':'))+'\n',encoding='utf-8')
    print(len(out),sum(len(g['events']) for g in out if g['tokens']),round(time.monotonic()-start,1),flush=True)
if __name__=='__main__':bind(int(sys.argv[1]));run()
