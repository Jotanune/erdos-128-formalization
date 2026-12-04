"""Independent unordered-complement count of all new primitive site tables."""
from common2 import *
from collections import defaultdict,Counter
import hashlib
def run():
    start=time.monotonic();g=graphs();adj6=g[6][1];p6=np.array(list(itertools.permutations(range(6))),dtype=np.int16);pairs=list(itertools.combinations(range(6),2));lut={}
    for h,A0 in enumerate(adj6):
        A=np.array(A0,dtype=np.int16);ks=sum(A[p6[:,i],p6[:,j]].astype(np.int32)<<k for k,(i,j) in enumerate(pairs))
        # A[p[i],p[j]] encodes observed[i,j]; observed position i has canonical index p[i].
        for key in np.unique(ks):lut[int(key)]=(h,p6[ks==key])
    with gzip.open(HERE/"localcut.pkl.gz","rb") as f:ours=pickle.load(f)
    gram=loadp("gram.pkl.gz");edge=np.load(HERE/"edge_flags.npz")["K"];ixs=[{s:j for j,s in enumerate(masks(a))} for a in adj6]
    kflags,_=erik.gen_tf_flags(4,2,g[2][1][1]);mf={z:i for i,z in enumerate(kflags)}
    tab={}
    for p,q in itertools.product(range(3),repeat=2):
        for e in (0,1):
            if e and p==q and p!=0:continue
            A=[[0,1,p&1,q&1],[1,0,p>>1,q>>1],[p&1,p>>1,0,e],[q&1,q>>1,e,0]]
            tab[p,q,e]=mf[erik.canon_flag(4,2,A)]
    for h8,B in enumerate(g[8][1]):
        A=np.array(B,dtype=np.int16);HH=[np.zeros(a.shape[1],dtype=np.int32) for a in ours];EE=[x.copy() for x in HH];eds=np.zeros((100,7),dtype=np.int32)
        for i,j in itertools.combinations(range(8),2):
            c=[v for v in range(8) if v not in (i,j)];cd=sum(B[c[u]][c[v]]<<k for k,(u,v) in enumerate(pairs));h,pm=lut[cd]
            a=np.sum(A[i,c][None,:].astype(np.int64)<<pm,axis=1);b=np.sum(A[j,c][None,:].astype(np.int64)<<pm,axis=1)
            n=len(ixs[h]);ai=np.array([ixs[h][int(x)] for x in a]);bi=np.array([ixs[h][int(x)] for x in b]);gi=ai*n+bi;gj=bi*n+ai
            np.add.at(HH[h],gi,1);np.add.at(HH[h],gj,1)
            if B[i][j]:
                np.add.at(EE[h],gi,1);np.add.at(EE[h],gj,1)
        for h in range(38):
            assert np.array_equal(HH[h],gram[6,h].getrow(h8).toarray()[0]),(h8,h,"all")
            assert np.array_equal(EE[h],ours[h][h8]),(h8,h,"edge")
        # Choose ordered roots and ordered cost sites first. Remaining four sites
        # are partitioned into two ordered unordered pairs. Factor 4 orders each pair.
        for u,v in itertools.permutations(range(8),2):
            if not B[u][v]:continue
            rem=[w for w in range(8) if w!=u and w!=v]
            sig={i:B[u][i]+2*B[v][i] for i in rem}
            for a,b in itertools.combinations(rem,2):
                rr=[i for i in rem if i not in (a,b)];p,q=sig[a],sig[b];e=B[a][b];ab=(p!=q and p>0 and q>0);empty=p==0 and q==0
                vals=np.array([1,e,int(ab)*e,int(empty)*e,int(empty),int(p==q and p>0),int(ab)],dtype=int)*8
                for c,d in itertools.combinations(rr,2):
                    f,g0=[i for i in rr if i not in (c,d)]
                    left=tab[sig[c],sig[d],B[c][d]];right=tab[sig[f],sig[g0],B[f][g0]]
                    eds[10*left+right]+=vals
        assert np.array_equal(eds,edge[h8]),(h8,"edgekernel")
    localout("independent_tables.json",dict(types=410,root6_types=38,edge_rooted_flag_pairs=100,edge_rooted_primitive_entries=int(edge.size),site6_mass_entries=int(sum(x.size for x in ours)),site6_edge_entries=int(sum(x.size for x in ours)),residue="0",seconds=time.monotonic()-start,source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest()))
    print("All entries coincide in 410 types",flush=True)
if __name__=="__main__":run()
