"""Transcribe a three-stage orbit cover with explicit inverse permutations."""
from itertools import permutations,combinations
import numpy as np
from colored_geometry_audit import BOX,read_archive
from colored_fixed_records import BASE,sha
from colored_exact_contraction import read,OUT

def tables():
    primary=BOX/"round3_base.pkl.gz";records=read_archive(primary)["graphs"]
    features=BOX/"round3_features.pkl.gz";f=read_archive(features)
    manifest=read(OUT/"manifest.json");assert sha(features)==manifest["source_sha256"][features.name]
    source=read(BASE/"build/colored-geometric-orbits.json");assert sha(primary)==source["source_sha256"][primary.name]
    pairs=list(combinations(range(6),2));P=np.array(list(permutations(range(6))),dtype=int)
    lookup={t:j for j,t in enumerate(pairs)}
    shift=np.array([[lookup[tuple(sorted((p[a],p[b])))] for a,b in pairs] for p in P])
    bits=np.arange(15)
    colors=np.empty((64,720),dtype=np.int64)
    for x in range(64): colors[x]=np.sum((((x>>P)&1)<<np.arange(6)),axis=1)
    def orbit(g):return np.sum((((g>>shift)&1)<<bits),axis=1)
    graphs=[sum(((row[a]>>b)&1)<<i for i,(a,b) in enumerate(pairs)) for row,_ in records]
    small=[sum((1-c)<<i for i,c in enumerate(col)) for _,col in records]
    owners=list(map(int,f["owner"]));masks=list(map(int,f["masks"]))
    assert len(owners)==len(masks)==5927 and len(graphs)==1031
    default=1<<30
    uncolored=[];where={};A=[default]*32768
    for g in graphs:
        if A[g]!=default:continue
        k=len(uncolored);uncolored.append(g);where[g]=k
        for pi,relabeled in enumerate(orbit(g)): A[int(relabeled)]=720*k+pi
    B=[default]*(64*len(uncolored));automorphisms=[]
    for r,(g,x) in enumerate(zip(graphs,small,strict=True)):
        rows=orbit(g)
        for pi in range(720):
            obj=int(rows[pi])
            if obj in where:B[64*where[obj]+int(colors[x,pi])]=720*r+pi
        automorphisms.append(np.flatnonzero((rows==g)&(colors[x]==x)))
    C=[default]*(64*len(graphs))
    for k,(r,mask) in enumerate(zip(owners,masks,strict=True)):
        for pi in automorphisms[r]:
            j=64*r+int(colors[mask,pi]);old=C[j]
            assert old==default or old//720==k
            C[j]=720*k+int(pi)
    assert sum(v!=default for v in A)==5789 and all(v!=default for v in B) and sum(v!=default for v in C)==8107
    fw=[sum(int(x)<<(3*i) for i,x in enumerate(p)) for p in P]
    bw=[sum(int(x)<<(3*i) for i,x in enumerate(p)) for p in np.argsort(P,axis=1)]
    return dict(forward=fw,backward=bw,uncolored=uncolored,graphs=graphs,small=small,owners=owners,masks=masks,stageA=A,stageB=B,stageC=C)

def emit():
    d=tables();ns="SparseHalfSuite.ColoredCuts.MaskCode"
    out=["import Main_ColoredCoverWitness",f"namespace {ns}"]
    for k,v in d.items():out.append("def "+k+" : Array Nat := readArray \""+",".join(map(str,v))+"\"")
    flags=[("dimensions","dimension"),("permutations_valid","permCheck"),("uncolored_cover","firstCheck"),("colored_cover","secondCheck"),("marked_cover","thirdCheck")]
    out+=["def archive : Atlas := ⟨"+",".join(d)+"⟩","theorem orbit_checks : "+" ∧ ".join("archive."+f+"=true" for _,f in flags)+" := by native_decide"]
    for i,(name,field) in enumerate(flags):
        projection=".2"*i+(".1" if i+1<len(flags) else "")
        out.append(f"theorem {name} : archive.{field}=true := orbit_checks{projection}")
    out+=[f"end {ns}",f"#print axioms {ns}.orbit_checks"]+[f"#print axioms {ns}.{v}" for v,_ in flags]
    return "\n".join(out)+"\n"

if __name__=="__main__":
    text=emit();file=BASE/"lean_suite/Main_ColoredCoverData.lean"
    if not file.exists() or file.read_bytes()!=text.encode():file.write_bytes(text.encode())
    print(file.name,sha(file))
