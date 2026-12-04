import os
for opt in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]='1'
from lift239_math import *
def main():
    files={}
    for pattern in ('lift239_*','AnchorRange239.*','AnchorMarkedDegree.*','LIFT239_AUDIT.md','Site7Physical.*','SITE7.md','site7_*','SLAB191_AND_477.md','slab191_*','slab477_*'):
        for p in HERE.glob(pattern):
            if p.name!='slab191_acceptance.json':files[p.name]=sha(p)
    assert len(get(HERE/'slab477_residue_controls.json'))==6
    assert sum(x['positive_definite'] for x in get(HERE/'slab477_residue_exact.json').values())==4320
    assert get(HERE/'site7_replay.json')['snapshots']==6
    assert len(get(HERE/'slab191_quota_gates.json'))==26
    for m in ['AnchorRange239','AnchorMarkedDegree','Site7Physical']:
        assert (HERE/(m+'.olean')).exists() and 'sorryAx' not in (HERE/(m+'.log')).read_text(encoding='utf-8-sig')
    emit('slab191_acceptance.json',dict(received_freezes={'239/10000':sha(REL/'FREEZE.json'),'191/8000':sha(H/'ENTREGA_489/world_191d8000/FREEZE.json')},audited_files=files))
    print(sha(HERE/'slab191_acceptance.json'))
if __name__=='__main__':main()

