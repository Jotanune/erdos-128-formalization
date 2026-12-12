"""Negative controls. All corruptions are in memory on newly read data."""
from pathlib import Path
import argparse,collections,copy,gzip,json,os,runpy
from unittest.mock import patch
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[k]='1'
def main(src,supp):
    here=Path(__file__).parent
    money=runpy.run_path(str(here/'check_ceilings.py'))
    gram=runpy.run_path(str(here/'check_gram.py'))
    quota=runpy.run_path(str(here/'check_quotas.py'))
    checks=[]
    def reject(name,reason,fun):
        try:fun()
        except ValueError as exc:
            if reason not in str(exc):raise
            checks.append(name)
        else:raise ValueError(('false acceptance',name))
    reject('duplicate JSON key','nonunique',lambda:money['strict']([('id',0),('id',1)]))
    meta=json.loads((supp/'terms/summands.json').read_bytes())['programs'][0]
    money['header'](src,'Lower',meta)
    broken=copy.deepcopy(meta);broken['excluded'][1]='1/2'
    reject('active interval wider than support','interval',lambda:money['header'](src,'Lower',broken))
    head,raw=next(money['unpack']((src/'data/terms/A0000.bin').read_bytes()))
    with gzip.open(supp/'terms/A.jsonl.gz')as f:item=json.loads(f.readline())
    def check(h=head,b=raw):return money['check_term'](item,h,b,[],1230,[0]*1230)
    check()
    reject('objective sign','mismatch',lambda:check((*head[:2],0,*head[3:])))
    reject('denominator','mismatch',lambda:check((*head[:4],head[4]+1)))
    def flip(blob,i):
        return blob[:i]+bytes([blob[i]^1])+blob[i+1:]
    reject('low coordinate','signed value',lambda:check(b=flip(raw,52)))
    reject('rounded coordinate','round',lambda:check(b=flip(raw,52+31)))
    reject('truncated row','signed value',lambda:check(b=raw[:52]))
    base=Path.read_bytes
    def mutate(name,i):
        return patch.object(Path,'read_bytes',lambda p:flip(base(p),i)if p.name==name else base(p))
    with mutate('perms.bin',4):
        reject('permutation inverse','inverse',lambda:gram['orders'](src))
    terms=gram['entries'](supp)
    with mutate('f0.bin',0):
        reject('Gram factor','factor digest',lambda:gram['factors'](src,terms))
    t=(src/'data/even/k0.bin').read_bytes()
    with mutate('k0.bin',6+int.from_bytes(t[4:6],'little')):
        reject('Gram coefficient','Gram entry',lambda:gram['factors'](src,terms))
    d=src/'data/chambers'
    a=(d/'t0.bin').read_bytes();b=(d/'c0.bin').read_bytes()
    rec=json.loads((d/'index.json').read_bytes())['records'][0]
    def ticket(x,y):
        f,rs,ws=quota['load'](x,y)
        quota['test_ticket'](0,rec,f,rs,ws,collections.Counter())
    ticket(a,b)
    reject('matrix entry','0, 0',lambda:ticket(a,flip(b,8+4*8)))
    reject('envelope price','envelope',lambda:ticket(flip(a,24*(72+4*rec['features']+2)),b))
    reject('profile out of capacity','capacity',lambda:ticket(flip(a,72*24+1),b))
    return {'rejected':checks,'count':len(checks)}
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source',required=True,type=Path)
    parser.add_argument('--supplement',required=True,type=Path)
    parser.add_argument('--output',required=True,type=Path)
    a=parser.parse_args()
    result=main(a.source,a.supplement)
    print(result)
    a.output.write_bytes((json.dumps(result,indent=2,sort_keys=True)+'\n').encode())
