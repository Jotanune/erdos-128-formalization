"""Larger numeric books using only the verified original executable IR."""
from pathlib import Path
import json,sys
from forest_direct_cor_delivery import BASE,HUB,bundles as direct,packet,digest
from forest_direct_cor_treereceipts import render as tree
from forest_direct_cor_stripereceipts import bundles as stripe
from forest_direct_cor_native_tasks import EXTRA
from forest_direct_cor_native import OWN,run
PREFIX='Main_ForestDirectCorFused'

def groups(kind):
    if kind=='Direct':
        rows=[g for k in range(25,34) for _,v in direct('Regular',k) for g in v]
        limit=765
    elif kind=='Clip':
        rows=[g for k in range(5,11) for _,v in stripe('Stripe',k) for g in v]
        limit=800
    else:raise ValueError(kind)
    assert rows and sum(len(g['events']) for g in rows)==len({e for g in rows for e in g['events']})
    for start in range(0,len(rows),limit):yield f'{PREFIX}{kind}{start//limit:03}',rows[start:start+limit]
def source(kind,mod,rows):return (packet if kind=='Direct' else tree)(mod,rows)
def seal(kind,first,last):
    data=json.loads((OWN/'direct-manifest.json').read_bytes())
    for name,h in data['files'].items():assert h==digest(OWN/name)
    guard=json.loads((OWN/'check-direct-controls.log.json').read_bytes())
    assert guard['returncode']==0 and guard['source_sha256']==digest(OWN/'DirectCorControls.lean')
    for name,rows in list(groups(kind))[first:last]:
        _,s=source(kind,name,rows)
        assert run(name,s,EXTRA),name
if __name__=='__main__':seal(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
