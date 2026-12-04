import os
for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','NUMEXPR_NUM_THREADS'): os.environ[key]='1'
from residue_separation import *
def scan(tag,I):
    from hashlib import sha256
    buf=(h/'c4_master'/(tag+'_primal.npz')).read_bytes();sha=sha256(buf).hexdigest();snapshot=work/('star_input_'+sha+'.npz');snapshot.write_bytes(buf)
    pp=np.load(snapshot)['primal'];p=[max(F(0),F.from_float(float(z))) for z in pp]
    den=math.lcm(*(x.denominator for x in p));cnt=np.array([int(x*den) for x in p],dtype=object)
    tot=int(cnt.sum());x=np.array([float(w/tot) for w in cnt]);rr=[];negative=0;direct=0
    for ti,t in enumerate(TYPES):
        ms=masks(t);n=len(ms);H=sparse.load_npz(h/'global'/f'hist_4_{ti}.npz');T=np.asarray(x@H).reshape(2,n,n,n,n)/40320
        E=T[1];K=T.sum(axis=0)
        for u,v in itertools.combinations(range(4),2):
            if not t[u][v]:continue
            for k in set(range(4))-{u,v}:
                if t[u][k] or t[v][k]:continue
                g=(((ms>>u)&1)-((ms>>v)&1)).astype(int)
                r=(g==0).astype(int);label=r*(2*((ms>>k)&1)-1)
                # rank 1 correction for the signed residue policy, two cut orientations averaged.
                z=-float(I)*K.sum(axis=(0,1))+E.sum(axis=(0,1))/4
                old=z+np.einsum('ij,ijkl->kl',np.outer(g,g),E)/4
                G=old+np.einsum('ij,ijkl->kl',np.outer(label,label),E)/4
                ev,V=np.linalg.eigh((G+G.T)/2)
                for a,w in zip(ev,V.T):
                    if a>=-1e-14:continue
                    negative+=1
                    oldB=min(float(w@(old+np.einsum('ij,ijkl->kl',np.outer(r,r),float(aa)*K+(float(dd)-.25)*E))@w) for aa,dd in lines.values())
                    if oldB < 0:continue
                    direct+=1
                    q=np.rint(w*100000).astype(np.int64)
                    if q[np.flatnonzero(q)[0]]<0:q=-q
                    def exact(ak,ae,add):
                        den=math.lcm(4,I.denominator,ak.denominator,ae.denominator)
                        km=np.ones((n,n),dtype=np.int64)*int(-I*den)+int(ak*den)*np.outer(r,r)
                        em=(den//4)*(1+np.outer(g,g))+int(ae*den)*np.outer(r,r)
                        if add:em+=(den//4)*np.outer(label,label)
                        tensor=np.stack((km,km+em)).astype(object)[:,:,:,None,None]*np.outer(q,q).astype(object)[None,None,None,:,:]
                        coo=H.tocoo();cols=np.zeros(410,dtype=object);np.add.at(cols,coo.row,coo.data.astype(object)*tensor.ravel()[coo.col])
                        return F(int(cnt@cols),tot*40320*den*10**10)
                    row=exact(F(0),F(0),True);olds={m:exact(aa,dd-F(1,4),False) for m,(aa,dd) in lines.items()}
                    if row<0<=min(olds.values()):rr.append(dict(root=ti,edge=[u,v],site=k,v=q.tolist(),new=str(row),earlier={m:str(f) for m,f in olds.items()}))
    res=dict(tag=tag,snapshot=snapshot.name,sha256=sha,floor=str(I),negative=negative,direct=direct,exact=rr)
    (work/('residue_star_'+tag+'.json')).write_text(json.dumps(res,indent=2)+'\n','utf8')
    print(tag,negative,direct,len(rr),[float(F(y['new'])) for y in rr[:5]])
if __name__=='__main__':
    for tag in sys.argv[2:]:scan(tag,F(sys.argv[1]))

