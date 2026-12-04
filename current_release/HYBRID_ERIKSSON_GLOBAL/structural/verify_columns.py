"""Independently count rooted columns via unordered support subsets and nested permutations."""
import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
import itertools,sys,json,hashlib,time
from pathlib import Path
from fractions import Fraction as F
HERE=Path(__file__).resolve().parent
REF=HERE.parent/"sources"/"second"
sys.path.insert(0,str(REF/"verify"))
from verify_zero_float import gen_tf_graphs_up_to
def independent(g):
    sums=[0]*5
    for A in itertools.combinations(range(8),4):
        edges=[(u,v) for u,v in itertools.combinations(A,2) if g[u][v]]
        if len(edges)!=2 or len(set(sum(edges,())))!=4:continue
        remainder=[j for j in range(8) if j not in A]
        for (u,v),(s,t) in itertools.permutations(edges):
            for a,b in [(u,v),(v,u)]:
                for k,l in [(s,t),(t,s)]:
                    def sig(x):return (g[x][a]+2*g[x][b],g[x][k]+2*g[x][l])
                    sc={x:sig(x) for x in remainder}
                    for h,i,j,n in itertools.permutations(remainder):
                        e=g[j][n]
                        sums[0]+=1;sums[1]+=g[h][i];sums[2]+=g[h][i]*g[a][h]*g[b][i]
                        if not e or sc[h]!=sc[j] or sc[i]!=sc[n]:continue
                        key=(sc[h],sc[i])
                        if key==((0,1),(0,2)):sums[3]+=1
                        if key in (((1,1),(2,2)),((1,2),(2,1)),((1,0),(2,0)),((0,1),(0,2))):sums[4]+=1
    return sums
def main():
    start=time.monotonic();rec=json.loads((HERE/"moment_rows.json").read_bytes());den=40320
    b,M,t=map(F,[rec["b"],rec["M"],rec["t"]]);ws=json.loads((REF/"certificates"/"d_star_n8_tight.json").read_bytes(),parse_float=F)["d_star_410"]
    assert t*M*(1-M)==F(1,2)-M and len(ws)==410
    graphs=gen_tf_graphs_up_to(8)[8][1];x=y=F(0)
    for i,g in enumerate(graphs):
        v=independent(g);assert v==rec["raw"][i]
        m,e,c,r,full=v
        a=(F(e,2)-c-4*b*m-4*t*t*r)/den;z=(F(e,8)-b*m-full/(4*M*M))/den
        assert a==F(rec["residual_values"][i]) and z==F(rec["flat_values"][i]);x+=a*ws[i];y+=z*ws[i]
    assert x/sum(ws)==F(rec["exact_residual_dual"]) and y/sum(ws)==F(rec["exact_flat_dual"])
    res=dict(types=len(graphs),exact_reconstruction=True,worst_raw_residual=0,table_sha256=hashlib.sha256((HERE/"moment_rows.json").read_bytes()).hexdigest(),seconds=time.monotonic()-start)
    (HERE/"columns_receipt.json").write_text(json.dumps(res,indent=2),encoding="utf-8");print(res)
if __name__=="__main__":main()

