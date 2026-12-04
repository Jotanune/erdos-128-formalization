import os
for opt in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]='1'
from lift239_math import *
files={}
for pat in ('b4west_*','s4p_*','S4PQuartets.*','S4P_AND_BRANCH477.md','external_counter_audit_b4west_extend_*.json'):
    for path in HERE.glob(pat):
        if path.name!='s4p_acceptance.json':files[path.name]=sha(path)
assert get(HERE/'s4p_verified.json')['host_prices']==2439500
assert get(HERE/'b4west_477_chain.json')['verified_prices']==13530
assert len(get(HERE/'b4west_expanded_replay.json'))==2
assert 'sorryAx' not in (HERE/'S4PQuartets.log').read_text(encoding='utf-8-sig')
emit('s4p_acceptance.json',dict(frozen_manifest='64e639a0632a0acfce947a174ab59036b72ea7b5076bd8756cd3de5a27d8feb9',verified=files))
print(sha(HERE/'s4p_acceptance.json'))

