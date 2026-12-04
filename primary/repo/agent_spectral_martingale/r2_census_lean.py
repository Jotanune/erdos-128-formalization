import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="3"
from r2_sdp_max import graphmap,verify
from r2_adversary import P,read
def arr(xs):return "#["+",".join(map(str,xs))+"]"
rows=graphmap();proof=read("r2_max_witnesses.json");verify(rows,proof)
parts=[[] for _ in range(8)]
for idx,(key,row) in enumerate(rows.items()):
    n=len(row["units"]);ms=[0]*n
    for i,j in row["edges"]:ms[i]|=1<<j;ms[j]|=1<<i
    g=f"⟨{arr(row['units'])},{arr(map(hex,ms))}⟩"
    c=proof[key]
    p=".cut "+c["sign"] if "sign" in c else ".gram "+str(c["scale"])+" "+arr(map(arr,c["factor"]))
    parts[idx%8].append((key,f"({g},{p})"))
for j,part in enumerate(parts):
    header="import R2_Census\nopen SpectralReplay R2Census\nset_option maxRecDepth 20000\nset_option maxHeartbeats 10000000\nnamespace R2Batch"+str(j)+"\n"
    for k in range(0,len(part),10):
        group=part[k:k+10]
        header+=f"def sub{k//10} : Array (Graph × Primal) := #["+",\n".join("-- "+id+"\n"+data for id,data in group)+"]\n"
    header+="def cases := "+" ++ ".join("sub"+str(k) for k in range((len(part)+9)//10))+"\n"
    header+=f"theorem certificate : (cases.size == {len(part)} && cases.all (fun a => bound a.1 a.2)) = true := by native_decide\n#print axioms certificate\nend R2Batch{j}\n"
    (P/"lean"/f"R2_Batch{j}.lean").write_text(header,encoding="utf-8")
