from probe import OUT,out
from common2 import *
def host_moments(A):
    edges=[sum(1<<j for j in range(8) if A[i][j]) for i in range(8)]
    @lru_cache(None)
    def match(mask):
        if not mask:return (1,0,0,0,0)
        first=mask&-mask;i=first.bit_length()-1;tail=mask^first
        r=list(match(tail));adj=tail&edges[i]
        while adj:
            x=adj&-adj;adj^=x;u=match(tail^x)
            for k in range(1,5):r[k]+=u[k-1]
        return tuple(r)
    m=match(255);return [F((2**k)*math.factorial(k)*m[k],math.perm(8,2*k)) for k in range(5)]
def main():
    H=[host_moments(A) for A in graphs()[8][1]];rec={}
    for path in sorted(OUT.glob("c3*_primal.npz")):
        p=[F(str(w)) for w in np.load(path)["primal"]];z=sum(p)
        m=[sum(x*r[t] for x,r in zip(p,H))/z for t in range(5)];v=m[2]-m[1]**2
        # The Gaussian nodes are diagnostics of the first three moments, not imposed graph densities.
        J=np.array([[float(m[i+j]) for i in range(2)] for j in range(2)])
        Q=np.array([[float(m[i+j+1]) for i in range(2)] for j in range(2)])
        nodes=np.linalg.eigvals(np.linalg.solve(J,Q)) if abs(np.linalg.det(J))>1e-14 else []
        rec[path.name]={"mu":list(map(str,m)),"rho":float(m[1]),"variance":str(v),"display_var":float(v),"gauss_nodes":[complex(v).real for v in nodes]}
    out("density_diagnostics.json",rec);print([(k,v["rho"],v["display_var"],v["gauss_nodes"]) for k,v in rec.items()])
if __name__=="__main__":main()

