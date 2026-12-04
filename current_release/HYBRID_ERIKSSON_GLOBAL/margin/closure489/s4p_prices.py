import os
for opt in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]='1'
from b4west_audit import *
from s4p_rows import keys,row,floor_at,factors
def run():
    old=get(HERE/'site7_prices.json');todo={k:HERE/v['snapshot'] for k,v in old.items()}
    for tag in ('p9west2385','p9east2385','p9west2375','p9east2375','p9west2380','p9east2380','p9steps238west','p9steps238east','p9outer2375'):
        for p in C.glob(tag+'_*_primal.npz'):
            k=p.name[:-11]
            if k not in todo:
                blob=p.read_bytes();sg=hashlib.sha256(blob).hexdigest();save=HERE/('s4p_'+sg[:18]+'.npz')
                if not save.exists():save.write_bytes(blob)
                todo[k]=save
    st={}
    for tag,p in todo.items():
        l,h=[F(z.replace('d','/')) for z in tag.split('_')[-2:]]
        ww=npf=[max(F(0),F.from_float(float(z))) for z in np.load(p)['primal']]
        d=max(x.denominator for x in ww);w=np.array([int(x*d) for x in ww],dtype=object)
        targets={}
        for b in map(F,['19/800','119/5000','477/20000']):
            if 8*b>l:continue
            I=floor_at(b,l,h);prices=[]
            for key in keys():
                _,v,den=row(key,b,l,h,I);price=F(int(v@w),int(sum(w))*den);prices.append((price,key))
            prices.sort();z=factors(l,h,I)[1]
            targets[str(b)]=dict(I=I,L=12*I*(1-h),U=z[0],degree_parameter=z[1],negative=[[k,q] for q,k in prices if q<0],minimum=prices[0][0],tested=len(prices))
        st[tag]=dict(rho=[l,h],file=p.name,sha=sha(p),targets=targets);emit('s4p_prices.json',st)
        print(tag,[(k,len(v['negative'])) for k,v in targets.items()],flush=True)
if __name__=='__main__':run()

