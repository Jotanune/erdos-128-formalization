import os
for q in ('OMP_NUM_THREADS','MKL_NUM_THREADS','OPENBLAS_NUM_THREADS'): os.environ[q]='1'
from residue_separation import *
def costing(rows,tag):
    check=json.loads((work/('residue_star_'+tag+'.json')).read_bytes());v=np.load(work/check['snapshot'])['primal']
    raw=[max(F(0),F.from_float(float(z))) for z in v];den=math.lcm(*(x.denominator for x in raw));num=np.array([int(x*den) for x in raw],dtype=object);tot=int(num.sum())
    ans=[]
    for key in rows:
        _,t,_,s,z=key.split('_');g=np.array([1 if a=='+' else -1 for a in s]);w=np.array(list(map(int,z.split('.'))))
        H=sparse.load_npz(h/'global'/f'hist_4_{t}.npz').tocoo();S=np.outer(w,w).astype(object)
        GG=(1+np.outer(g,g))
        def evaluate(I):
            d=math.lcm(4,I.denominator);base=np.zeros((len(g),len(g)),dtype=np.int64)+int(-I*d)
            bill=np.stack((base,base+(d//4)*GG)).astype(object)[:,:,:,None,None]*S[None,None,None,:,:]
            a=np.zeros(410,dtype=object);np.add.at(a,H.row,H.data.astype(object)*bill.ravel()[H.col])
            return F(int(num@a),d*tot*40320*10**10)
        values={str(b):str(evaluate(i)) for b,i in [(F(239,10000),F(198749,5000000)),(F(19,800),F(196871,5000000))]}
        ans.append(dict(policy=key,price_by_beta=values))
    return ans
out={}
for fn in ('residue_RC4_directions.json','residue_RC4_c8_directions.json'):
    rows=json.loads((work/fn).read_bytes())
    for tag,kk in rows.items():
        if kk:out[tag]=costing(kk,tag)
p=work/'rc4_lower_floor.json';p.write_text(json.dumps(out,indent=2)+'\n','utf8')
for tag,rows in out.items():print(tag,{s:min(float(F(row['price_by_beta'][s])) for row in rows) for s in rows[0]['price_by_beta']})
