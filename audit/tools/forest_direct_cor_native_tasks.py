"""Replay original numerical files with the extracted one-thread forest IR; test a damaged final row first."""
import sys,json
from forest_direct_cor_native import OWN,SHARED,prepare,run
from forest_direct_cor_native_build import UNIT
from forest_direct_cor_delivery import BASE,HUB,bundles as direct,packet,digest
from forest_direct_cor_stripereceipts import bundles as stripe
from forest_direct_cor_treereceipts import render as tree
from forest_direct_packed import pack
import forest_native_run as official
from forest_native_build import NATIVE
EXTRA=['--load-dynlib=./lib'+UNIT+'.so','--plugin=./lib'+UNIT+'.so']
def probe():
    prepare();shared=[v.replace('=./lib','=../joint-native/lib') for v in NATIVE]
    _,g=next(direct('Regular',34))
    first=pack({'box':g[0]['region'],'witness':g[0]['proof']})
    bad=first.rsplit(';',1)[0]+';0'
    _,s=next(stripe('Stripe',8))
    def row(q):return ','.join(v for pair in q['box'] for v in pair)+'@'+'|'.join(q['tokens'])
    good=row(s[0]); coordinates,fields=bad.split(';',1)
    clipbad=coordinates+'@c:'+fields
    values=[('a',f'finalTable "{first}" 1=true'),('b',f'finalTable "{first}|{bad}" 2=false'),
            ('c',f'clipTable "{good}" 1=true'),('d',f'clipTable "{good}#{clipbad}" 2=false')]
    p=OWN/'DirectCorControls.lean'
    src=['import Main_ForestDirectCorTreeDecode','open SparseHalfSuite.Cuts.DirectPanels.Correlated']
    for name,pred in values:
        src+=[f'theorem {name} : {pred} := by native_decide','#print axioms '+name]
    p.write_bytes(('\n'.join(src)+'\n').encode())
    official.OUT=OWN
    got=official.run('check-direct-controls',shared+EXTRA+['-o','DirectCorControls.olean',p.name],56)
    assert got['returncode']==0 and got['output'].count('Lean.ofReduceBool')==4
    return got
def verify_one(kind,index):
    loads=direct('Regular',index) if kind=='direct' else stripe('Stripe',index)
    produce=packet if kind=='direct' else tree
    for name,rows in loads:
        _,s=produce(name,rows)
        assert run(name,s,EXTRA),name
if __name__=='__main__':
    if sys.argv[1]=='probe':probe()
    else:
        data=json.loads((OWN/'direct-manifest.json').read_bytes())
        for name,h in data['files'].items():assert h==digest(OWN/name)
        test=json.loads((OWN/'check-direct-controls.log.json').read_bytes())
        assert test['returncode']==0 and test['source_sha256']==digest(OWN/'DirectCorControls.lean')
        for k in map(int,sys.argv[2:]):verify_one(sys.argv[1],k)
