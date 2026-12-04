import os
for v in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):os.environ[v]='1'
from residue_separation import *
sys.path.insert(0,str(h/'audit'));import upt
from math import comb
from hashlib import sha256
import gzip,pickle
def bs(c,stop,depth=16):
    q=[x*stop**j for j,x in enumerate(c)]
    B=[sum(F(comb(i,j),comb(4,j))*q[j] for j in range(i+1)) for i in range(5)]
    def walk(v,d):
        if min(v)>=0:return True
        if d==0 or min(v[0],v[-1])<0:return False
        cells=[v]
        while len(cells[-1])>1:cells.append([(l+r)/2 for l,r in zip(cells[-1],cells[-1][1:])])
        return walk([a[0] for a in cells],d-1) and walk([a[-1] for a in cells[::-1]],d-1)
    return walk(B,depth)
def theta(b,l,H,cap):
    w=k=F(1,2);R=H-8*b;full=upt.strengthened_theta(b,0,k,l,H)
    if l<=4*cap-1:return full,full
    lo=F(0);hi=full
    for _ in range(15):
        m=(lo+hi)/2
        if bs(upt.power_coefficients(m,b,k,l,w,R),4*cap-1):hi=m
        else:lo=m
    return full,hi
def co(b,k,l,t):
    a0=t*l/2;a1=1-t;a2=t/(2*l)
    return [F(1,2),F(1,2),a0/2,-4*b*a0-2*b,-4*b*a1,-4*b*a2-2*b,k,-k+a2/2,a1/2]
def main():
    tags=['c8hard239a_23443d80000_47597d160000','c6mid239b_49019d160000_4973d16000'];H=[F(47597,160000),F(4973,16000)]
    with gzip.open(h/'global/physical.pkl.gz','rb') as f:raw=pickle.load(f)
    refs=json.loads((h/'global/coeff_input_original.json').read_bytes())['rule4_specs']
    out={}
    for tag,hi in zip(tags,H):
        buf=(h/'c4_master'/(tag+'_primal.npz')).read_bytes();name='upt_alpha_'+sha256(buf).hexdigest()+'.npz';(work/name).write_bytes(buf)
        pp=np.load(work/name)['primal'];p=[max(F(0),F.from_float(float(z))) for z in pp];ss=sum(p);p=np.array([v/ss for v in p],dtype=object)
        ans=[]
        for i,spec in enumerate(refs):
            if not spec['is_bip']:continue
            key=f't4_{i}';A=raw[key].reshape(410,-1,9)
            assert A.shape[1]==1;vals=(p@A[:,0,:].astype(object))/40320
            for b,cap in [(F(239,10000),F(93,250)),(F(19,800),F(373,1000))]:
                for l in [F(1,12),F(1,10),F(1,3),F(1,2),F(2,3),F(1),F(3,2)]:
                    a,t=theta(b,l,hi,cap)
                    old=sum(vals*co(b,F(1,2),l,a));new=sum(vals*co(b,F(1,2),l,t))
                    ans.append(dict(rule=key,b=str(b),cap=str(cap),lam=str(l),old=str(old),new=str(new),theta_old=str(a),theta=str(t),split=new<0<=old))
        out[tag]=dict(snapshot=name,comparisons=len(ans),strict=sum(F(r['theta'])<F(r['theta_old']) for r in ans),new_violations=sum(r['split'] for r in ans),rows=ans)
        print(tag,out[tag]['comparisons'],out[tag]['strict'],out[tag]['new_violations'],flush=True)
    (work/'upt_alpha_gate.json').write_text(json.dumps(out,indent=2)+'\n','utf8')
if __name__=='__main__':main()
