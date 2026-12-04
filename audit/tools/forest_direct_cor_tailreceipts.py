"""Compressed Lean receipts for all tail groups that use only direct and neighborhood rules."""
from pathlib import Path
import json,sys
from fractions import Fraction as F
from forest_direct_cor_trees import BASE,LEGACY,residual,bind
from forest_direct_cor_tail import TAIL
from forest_direct_cor_alternates import conversion
from forest_direct_cor_treereceipts import render,ensure
from forest_direct_cor_stripereceipts import fast_cost
from forest_direct_cor_delivery import check_file,digest
FILE=BASE/'build/forest-direct-cor-tail-direct.json'
def prepare():
    rows=[];pins={}
    for p in sorted(TAIL.glob('*.json')):
        d=json.loads(p.read_bytes());pins[p.name]=digest(p)
        for g in d['groups']:
            if g['tokens'] and not g['joint']:rows.append(conversion(g))
    assert sum(len(g['events']) for g in rows)==117
    FILE.write_bytes((json.dumps(dict(files=pins,groups=rows),separators=(',',':'))+'\n').encode())
def bundles():
    if not FILE.exists():return
    d=json.loads(FILE.read_bytes())
    for name,pin in d['files'].items():assert digest(TAIL/name)==pin
    rows=[];total=0;number=0
    for g in d['groups']:
        cost=fast_cost(g)
        if rows and total+cost>25000:
            yield f'Main_ForestDirectCorTailDirect{number:03}',rows
            rows=[];total=0;number+=1
        rows.append(g);total+=cost
    if rows:yield f'Main_ForestDirectCorTailDirect{number:03}',rows
def run():
    for name,rows in bundles():ensure(name,rows)
if __name__=='__main__':
    if sys.argv[1]=='prepare':bind(int(sys.argv[2]));prepare()
    else:run()
