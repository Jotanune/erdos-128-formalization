import os
for opt in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):os.environ[opt]='1'
from slab477_residue import *
def positive_integer(A):
    a=[[int(x) for x in r] for r in A];n=len(a);last=1
    for j in range(n):
        diag=a[j][j]
        if diag<=0:return False
        for i in range(j+1,n):
            for k in range(i,n):
                num=diag*a[i][k]-a[i][j]*a[j][k]
                out,rem=divmod(num,last);assert rem==0
                a[i][k]=a[k][i]=out
        last=diag
    return True
def run():
    masks,hist=recipe(1);n=len(masks);pairs=arms(masks);cases=get(HERE/'site7_prices.json');test=get(HERE/'slab477_residual_results.json');jobs=[(a,b,mode) for a,b in pairs for mode in CURVES]
    result={}
    for tag,z in test.items():
        I=F(z['I']);q=cases[tag];data=np.load(HERE/q['snapshot'])['primal'];p=[max(F(0),F.from_float(float(v))) for v in data]
        m=max(x.denominator for x in p);wi=np.array([int(m*x) for x in p],dtype=object)
        weighted=np.zeros(2*n**4,dtype=object);np.add.at(weighted,hist.col,hist.data.astype(object)*wi[hist.row]);weighted=weighted.reshape(2*n*n,n*n)
        arr=np.array([recipe_array(n,a,b,I,mode)[0].ravel() for a,b,mode in jobs])
        # Each denominator is a separate positive scale, irrelevant to PSD.
        mats=(arr.astype(object)@weighted).reshape(-1,n,n);cnt=0
        for mat in mats:
            assert positive_integer(mat+mat.T);cnt+=1
        result[tag]=dict(primal_sha=q['sha'],positive_definite=cnt,strict_leading_minors=cnt*n,floor=str(I))
        emit('slab477_residue_exact.json',result)
        print(tag,cnt,flush=True)
if __name__=='__main__':run()

