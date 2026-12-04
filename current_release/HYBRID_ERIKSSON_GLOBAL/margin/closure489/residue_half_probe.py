import os
for key in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS','NUMEXPR_NUM_THREADS'): os.environ[key]='1'
from residue_separation import *
def co(b,hi,L,mode):
    a,d=lines[mode];rem=hi/2-4*b
    c=-2*b+rem*L/2;h=rem/(2*L)-2*b
    p=max(0,h)
    return c,h,(1+4*p)*a+p,(1+4*p)*d-F(1,4)-2*p
def raw(h,ms,t):
    # All signature subsets cut out by adjacency to some subtuple, and its complement.
    out=set()
    for k in range(1,16):
        for v in (ms&k==0,ms&k!=0,ms==k):out.add(tuple(v))
    for u,v in itertools.combinations(range(4),2):
        a,b=[j for j in range(4) if j not in (u,v)]
        if t[u][v] and t[a][b]:
            U=(ms&((1<<u)|(1<<v))!=0)&(ms&((1<<a)|(1<<b))!=0)
            out.update((tuple(U),tuple(~U)))
    return sorted(out)
def exact(ti,g,v,c,h,ar,er,num,tot):
    H=sparse.load_npz(hybrid/'global'/f'hist_4_{ti}.npz').tocoo()
    den=math.lcm(4,*(F(i).denominator for i in (c,h,ar,er)))
    g=np.asarray(g,dtype=np.int64);s=(g==0).astype(np.int64);G=np.outer(g,g);S=np.outer(s,s)
    K=int(c*den)+int(h*den)*G+int(ar*den)*S;E=(1+G)*(den//4)+int(er*den)*S
    W=np.outer(v,v).astype(object)
    ar=np.stack((K,K+E)).astype(object)[:,:,:,None,None]*W[None,None,None,:,:]
    col=np.zeros(410,dtype=object);np.add.at(col,H.row,H.data.astype(object)*ar.ravel()[H.col])
    return F(int(num@col),tot*40320*den*10**10)
hybrid=h
def probe(tag,b,hi):
    vv=np.load(hybrid/'c4_master'/(tag+'_primal.npz'))['primal']
    rawp=[max(F(0),F.from_float(float(z))) for z in vv];dp=math.lcm(*(z.denominator for z in rawp))
    num=np.array([int(z*dp) for z in rawp],dtype=object);tot=int(num.sum());p=np.array([float(i/tot) for i in num])
    rng=np.random.default_rng(128);candidates={};checks=0
    for ti,t in enumerate(TYPES):
        ms=masks(t);n=len(ms);hist=sparse.load_npz(hybrid/'global'/f'hist_4_{ti}.npz')
        E=np.asarray(p@hist).reshape(2,n,n,n,n)/40320;K=E.sum(axis=0);E=E[1]
        A=K.sum(axis=(0,1));B=E.sum(axis=(0,1))
        for sf in raw(ti,ms,t):
            s=np.asarray(sf,dtype=np.int64);idx=np.flatnonzero(s==0)
            if not (1<=len(idx)<=12) or s.sum()==0:continue
            bank=signs(len(idx));pats=np.zeros((len(bank),n));pats[:,idx]=bank
            ss=np.outer(s,s);rK=np.einsum('ij,ijkl->kl',ss,K);rE=np.einsum('ij,ijkl->kl',ss,E)
            for L in (F(1,28),F(1,14),F(1,8),F(1,4),F(1,2),F(2,3)):
                c,h,_,_=co(b,hi,L,'flat');M0=float(c)*A+B/4;G=float(h)*K+E/4
                for mode in ('flat','diluted','high','random'):
                    _,_,ak,ae=co(b,hi,L,mode);offset=M0+float(ak)*rK+float(ae)*rE
                    x=np.ones(n);previous=None
                    for _ in range(5):
                        Fg=np.einsum('ijkl,k,l->ij',G,x,x,optimize=True)
                        k=int(np.argmin(np.einsum('ij,ij->i',pats@Fg,pats)))
                        if k==previous:break
                        previous=k;g=pats[k]
                        M=offset+np.einsum('i,j,ijkl->kl',g,g,G,optimize=True);ls,vec=np.linalg.eigh((M+M.T)/2)
                        checks+=1;x=vec[:,0]
                        if ls[0]<-1e-13:
                            q=float(x@M0@x);Q=np.einsum('ijkl,k,l->ij',G,x,x,optimize=True)
                            def old(z):return q+z@Q@z
                            if min(old(g),old(g+s),old(g-s))>=-1e-15:
                                w=np.round(x*100000).astype(np.int64)
                                if w[np.flatnonzero(w)[0]]<0:w=-w
                                key=ti,mode,L,tuple(map(int,g)),tuple(map(int,w));candidates[key]=ls[0]
    accepted=[]
    for (ti,mode,L,g,w),z in sorted(candidates.items(),key=lambda i:i[1])[:40]:
        c,h,aa,dd=co(b,hi,L,mode)
        g=np.array(g);w=np.array(w);s=(g==0).astype(np.int64)
        price=exact(ti,g,w,c,h,aa,dd,num,tot)
        cmp=[exact(ti,gg,w,c,h,0,0,num,tot) for gg in (g,g+s,g-s)]
        if price<0<=min(cmp):
            accepted.append(dict(ti=ti,mode=mode,ell=str(L),price=str(price),old=[str(e) for e in cmp],policy=g.tolist(),weight=w.tolist()))
    js=dict(primal=tag,b=str(b),hi=str(hi),evaluations=checks,numerical_candidates=len(candidates),exact=accepted)
    (work/('residue_half_'+tag+'.json')).write_text(json.dumps(js,indent=2)+'\n','utf8')
    print(tag,checks,len(candidates),[(float(F(a['price'])),a['ti'],a['mode']) for a in accepted[:7]],flush=True)
if __name__=='__main__':probe(sys.argv[1],F(sys.argv[2]),F(sys.argv[3]))
