"""Reconstruct the archived feature tables from labelled draws in exact integer arithmetic."""
from fractions import Fraction as F
from itertools import permutations
import numpy as np
from colored_geometry_audit import BOX, OUT, read_archive, dump, sha

T,A,C=F(489,20000),F(919,2500),F(163,500)
PERM=np.array(list(permutations(range(6))),dtype=np.int64).T
N=PERM.shape[1]

def verify():
    sources=[BOX/name for name in ("round3_base.pkl.gz","round3_features.pkl.gz","round3_integer_features.pkl.gz","round3_features.py","round3_common.py")]
    graphs=read_archive(sources[0])["graphs"]
    marks=read_archive(sources[1])
    main,aux=read_archive(sources[2])
    sets=[set(),set()]
    n_checked=[0,0]
    masks_checked=0
    def checker(group,idx):
        table=(main,aux)[group]
        def check(name,*terms):
            observed=sum(F(c)*int(v.sum()) for c,v in terms)/N
            nums,den=table[name]
            assert observed==F(int(nums[idx]),int(den)),(group,idx,name,observed,int(nums[idx]),den)
            sets[group].add(name)
            n_checked[group]+=1
        return check
    for gid,(row,col) in enumerate(graphs):
        edge=np.array([[(v>>j)&1 for j in range(6)] for v in row],dtype=np.int64)
        x0=1-np.asarray(col,dtype=np.int64)
        X=x0[PERM];Y=1-X;K=1-2*X
        E=edge[PERM[:,None,:],PERM[None,:,:]]
        def u(i,j):return X[i]*X[j]*E[i,j]
        def j(i,k):return Y[i]*Y[k]*E[i,k]
        chk=checker(0,gid)
        for k,v in (("yWW",Y[0]*X[1]*X[2]*E[0,1]*E[0,2]),("ydW",Y[0]*Y[1]*X[2]*E[0,1]*E[0,2]),
                    ("xy",X[0]*Y[1]),("xx",X[0]*X[1]),("yy",Y[0]*Y[1])):
            chk(k,(1,v))
        cubic=K[0]*K[1]*K[2]
        chk("C26X",(F(1,2),u(0,1)*Y[2]),(F(1,2),K[2]*X[0]*Y[1]*E[0,1]),(C/8,cubic),(-T,Y[2]))
        chk("C26Y",(F(1,2),j(0,1)*(Y[2]-K[2])),(C/8,cubic),(-T,Y[2]))
        for side,co in enumerate((X,Y)):
            for partner,ac in enumerate((X,Y)):
                for ed in (0,1):
                    a=co[0]*ac[3]*(E[0,3]==ed)
                    tag=f"{side}{partner}{ed}"
                    chk("floor"+tag,(1,a*E[0,1]),(-4*T,a))
                    chk("cross"+tag,(1,a*(1-co[1])*E[0,1]),(-2*T,a))
                    chk("window"+tag,(A,a*E[0,2]),(-4*T*A,a),(-1,a*E[0,1]*E[0,2]),(4*T,a*E[0,1]))
                    def new_x(v):return X[v]*(1-E[0,v])+Y[v]*E[v,3]
                    diff=(new_x(1)==new_x(2)).astype(np.int64)-(X[1]==X[2])
                    chk("swap"+tag,(F(1,2),a*E[1,2]*diff))
        for n,ed in ((1,0),(2,0),(2,1)):
            a=X[0] if n==1 else X[0]*X[1]*(E[0,1]==ed)
            i,k,l,m=range(n,n+4)
            def residual(v):return Y[v]*(1-E[0,v]*(E[1,v] if n==2 else 1))
            cr=X[l]*residual(m)*E[l,m]
            both=residual(l)*residual(m);er=both*E[l,m]
            z=f"{n}_{ed}"
            chk("rootx"+z,(F(1,2),a*u(i,k)*both),(-T,a*both),(F(1,2),a*K[i]*residual(k)*cr),(F(1,8),a*K[i]*K[k]*er))
            chk("rooty"+z,(F(1,2),a*j(i,k)*both),(-T,a*both),(-F(1,4),a*K[i]*residual(k)*(j(l,m)+er)),(F(1,8),a*K[i]*K[k]*er))
            chk("altX"+z,(F(1,2),a*u(i,k)*residual(l)),(-T,a*residual(l)),(F(1,2),a*K[i]*cr),(C/8,a*K[i]*K[k]*K[l]))
            chk("altY"+z,(F(1,2),a*j(i,k)*residual(l)),(-T,a*residual(l)),(-F(1,4),a*K[i]*(j(l,m)+er)),(C/8,a*K[i]*K[k]*K[l]))
        cycle=Y[:5].prod(axis=0)*E[0,1]*E[1,2]*E[2,3]*E[3,4]*E[4,0]
        cover=E[:5,5].sum(axis=0)
        overlap=Y[0]*Y[1]*X[2]*E[0,2]*E[1,2]
        for k,v in (("C5Y",cycle),("xC5Y",X[5]*cycle),("C5cover",X[5]*cycle*cover),
                    ("parity",X[5]*cycle*(2-cover)),("edgeXoverlap",overlap*E[0,1]),("sharedX",overlap)):
            chk(k,(1,v))
        stabilizer=np.all(X==x0[:,None],axis=0)&np.all(E==edge[:,:,None],axis=(0,1))
        assert stabilizer.any()
        valid=set()
        valid_masks=set()
        orbits={}
        for mask in range(64):
            if any(mask>>i&1 and (x0[i] or (mask&row[i])) for i in range(6)):continue
            bits=(mask>>PERM)&1
            rep=int(((bits[:,stabilizer])*(1<<np.arange(6))[:,None]).sum(axis=0).min())
            label=marks["lookup"][gid][mask]
            assert marks["owner"][label]==gid and marks["masks"][label]==rep
            assert orbits.setdefault(rep,label)==label
            valid_masks.add(mask)
            valid.add(label)
            masks_checked+=1
        assert set(marks["lookup"][gid])==valid_masks and set(marks["lookup"][gid].values())==valid
        for idx in valid:
            mask=int(marks["masks"][idx])
            U=(mask>>PERM)&1;R=Y-U
            chk=checker(1,idx)
            chk("regime",(1,U[0]),(-F(1,2),K[1]))
            chk("U_mass",(1,U[0]))
            for tag,g,sign in (("U",U,1),("R",R,-1)):
                for label,b in (("x",X),("y",Y)):
                    for ed in (0,1):
                        a=g[0]*b[2]*(E[0,2]==ed)*X[1]
                        chk("threshold"+tag+label+str(ed),(sign,a*E[0,1]),(-F(sign,2),a))
            for tag,g in (("R",R),("U",U)):
                for h,rate in ((0,"0"),(1,"0.5"),(2,"1")):
                    def prices(v,s,l):
                        den=Y[s]*g[l]
                        buy=h*K[s]*g[l]+(2-h)*g[v]*K[s]*Y[l]
                        full = 4*X[v]*den+Y[v]*buy
                        opposite = Y[v]*(4*den-buy)
                        # Expanded indicator polynomial used by the formal row evaluator.
                        field = 4*X[v]*den+h*Y[v]*K[s]*g[l]+(2-h)*g[v]*K[s]*Y[l]
                        assert np.array_equal(full,field) and np.array_equal(opposite,4*den-field)
                        return den,full,opposite
                    d,a,b=prices(0,2,3);e,aa,bb=prices(1,4,5)
                    for side,v in (("X",a*aa),("Y",b*bb)):
                        chk(tag+side+rate,(F(1,32),E[0,1]*v),(-T,d*e))
            def sat(v,z):return 2*(X[v]+U[v])*R[z]+R[v]*(K[z]-2*U[z])
            p,q=sat(0,2),sat(1,3)
            chk("satX",(F(1,8),E[0,1]*p*q),(-T,R[2]*R[3]))
            chk("satY",(F(1,8),E[0,1]*(2*R[2]-p)*(2*R[3]-q)),(-T,R[2]*R[3]))
    assert sets==[set(main),set(aux)] and n_checked==[len(main)*1031,len(aux)*5927]
    return {"types":1031,"marked_types":5927,"unquotiented_marks":masks_checked,
            "permutations":N,"unmarked_features":sorted(main),"marked_features":sorted(aux),"entries":n_checked,
            "source_sha256":{p.name:sha(p) for p in sources}}

if __name__=="__main__":
    result=verify()
    dump(OUT/"build/colored-feature-orbits.json",result)
    print(result["entries"],result["unquotiented_marks"])
