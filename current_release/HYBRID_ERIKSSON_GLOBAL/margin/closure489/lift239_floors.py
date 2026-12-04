import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[k]="1"
from lift239_math import *
P=H/'c2_physical/next/cheap_improve'
sys.path.insert(0,str(P));import density_check
def run():
    cases=[('239/10000','319/8000','3197/10000','0'),('239/10000','997/25000','3197/10000','319/8000'),('239/10000','1/25','151/500','997/25000'),('19/800','3947/100000','3197/10000','0')]
    out=[]
    for n,raw in enumerate(cases):
        b,i,u,l=map(F,raw);z=density_check.replay(b,i,u,il=l)
        if n==0:
            src=P/'recheck_239d10000_319d8000_3197d10000.json';expected=get(src)
        else:
            src=P/('paired_'+'_'.join(q.replace('/','d') for q in raw)+'.json');expected=get(src)['second']
        assert z==expected and F(z['minimum'])>0
        out.append(dict(src=src.name,sha=sha(src),parameters=raw,verified=z['verified'],empty=z['empty'],max_depth=z['depth'],minimum=z['minimum']))
        emit('lift239_floor_replay.json',out);print(raw,z['verified'],flush=True)
if __name__=='__main__': run()

