import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="3"
from r4_balance import *
from r4_hs import verify as hsverify

def all_rows():
    records=read("r4_balance.json")+read("r4_balance_stress.json")+read("r4_dual_search.json")["rows"]
    unique={digest(t["row"]):t for t in records}
    return records,unique

def check_face(r,z):
    A,w=arrays(r);u=r["units"];p=int(z["p"]);N=sum(u);n=len(u)
    ii=[i for i in range(n) if i!=p];a=np.array(u)[ii].astype(object);up=u[p]
    V=z["V"].astype(object);H=z["H"].astype(object);J=z["J"].astype(object)
    # The producer uses the underlying array's default unstable argsort to
    # select the repair pair when several integer weights tie.
    inds=np.argsort(np.asarray(a,dtype=np.int64));b,c=map(int,inds[-2:])
    S=10**9;g=10**16;fac=2*a[b]*a[c];D=S*fac;R=V*fac
    diff=up**2*S-a@V@a;R[b,c]+=diff;R[c,b]+=diff
    assert np.all(R==R.T) and np.all(R.diagonal()==D) and a@R@a==D*up**2
    residual=g*R-D*(H@H.T);assert np.all(2*residual.diagonal()>=np.abs(residual).sum(axis=1))
    C=(A[np.ix_(ii,ii)]-A[ii,p,None]-A[ii,p][None,:]).astype(int).astype(object)*np.outer(a,a)
    P0=F(sum(u[i]*u[j] for i,j in r["edges"]),N*N);hi=P0+F(int((C*R).sum()),2*N*N*int(D))
    y=z["y"].astype(object);mu=int(z["mu"])
    JJ=g*(C*S*up**2+2*N*N*(np.diag(y)*up**2+mu*np.outer(a,a)))-(J@J.T)*(2*N*N*S*up**2)
    loss=sum(max(0,sum(abs(v) for v in row)-abs(row[i])-row[i]) for i,row in enumerate(JJ))
    lo=P0-F(int(y.sum())+mu,S)-F(int(loss),2*N*N*S*up**2*g)
    assert lo<=hi<=F(7,100)
    return lo,hi

def main(make):
    records,unique=all_rows();summary=[]
    witness={t["id"]:t for t in read("r4_hs.json")}
    path=P/"r4_faces.zip"
    with zipfile.ZipFile(path,"w" if make else "r") as archive,zipfile.ZipFile(P/"r4_hs_factors.zip") as hs:
        for key,t in unique.items():
            r=t["row"];admissible(r);assert admiss(r)
            if t["batch"]=="HS":
                with np.load(io.BytesIO(hs.read(key))) as c:lo,hi=hsverify(r,c["V"],c["H"],int(c["p"]))
                assert lo==F(witness[key]["lo"]) and hi==F(witness[key]["hi"])<=F(7,100)
            elif make:
                A,w=arrays(r);_,lo,hi,c=rect(A,w,r)
                assert (lo,hi)==check_face(r,c)
                buf=io.BytesIO();np.savez_compressed(buf,**c);archive.writestr(key,buf.getvalue())
            else:
                with np.load(io.BytesIO(archive.read(key))) as c:lo,hi=check_face(r,c)
            summary.append(dict(id=key,batch=t["batch"],lo=str(lo),hi=str(hi)))
    if make:(P/"r4_faces.json").write_text(json.dumps(summary,separators=(",",":")))
    else:assert summary==read("r4_faces.json")
    print("rational faces",len(records),len(unique),max(float(F(t["hi"])) for t in summary))
    return len(records),len(unique)
if __name__=="__main__":main(len(sys.argv)>1 and sys.argv[1]=="make")
