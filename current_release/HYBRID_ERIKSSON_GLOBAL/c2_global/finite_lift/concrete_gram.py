from catalogue import *
import gzip,pickle
def main():
    H=gen_tf_graphs_up_to(8);type_adj=H[6][1][1]
    roots=[sum(int(x)<<j for j,x in enumerate(row)) for row in type_adj]
    dual=json.loads((HERE.parent/"ratchet/c3w243_dual.json").read_bytes());entry=next(r for r in dual if r["family"]=="gram_6_1")
    V=entry["V"][0]; sig=masks0(type_adj);scores=[0]*64
    for s,c in zip(sig,V,strict=True):scores[s]=c
    A=code(type_adj);per=np.array(list(itertools.permutations(range(8))),dtype=np.int16).T
    values=[];c=np.array(scores,dtype=np.int64)
    for G in H[8][1]:
        g=np.array(G,dtype=np.int32);typ=np.zeros(per.shape[1],dtype=np.int32)
        for k,(i,j) in enumerate(itertools.combinations(range(6),2)):typ+=g[per[i],per[j]]<<k
        p=per[:,typ==A]
        s,t=[sum(g[p[i],p[j]]<<i for i in range(6)) for j in (6,7)]
        values.append(sum(map(int,c[s]*c[t])))
    with gzip.open(HERE.parent.parent/"global/gram.pkl.gz","rb") as f:raw=pickle.load(f)[6,1].tocoo()
    ex=[0]*410
    for i,j,z in zip(raw.row,raw.col,raw.data):a,b=divmod(int(j),len(V));ex[int(i)]+=int(z)*V[a]*V[b]
    assert values==ex
    met={"family":"gram_6_1","active_weight":entry["weight"],"vector":V,"root_edge_masks":roots,"mask_scores":scores,"denominator":40320,"compared":410,"max_difference":0,"raw":values}
    (HERE/"concrete_gram_receipt.json").write_text(json.dumps(met,indent=2),encoding="utf-8")
    print("verified",len(ex))
    rootstr="#["+",".join(map(str,roots))+"]";scorestr="#["+",".join(map(str,scores))+"]"
    fragment=(HERE/"GramFragment.txt").read_text(encoding="utf-8").replace("ROOT_TABLE",rootstr).replace("SCORE_TABLE",scorestr)
    p=HERE/"Prices243.lean";t=p.read_text(encoding="utf-8").split("-- ACTIVE GRAM\n")[0]
    if "import Mathlib.Tactic.FinCases" not in t:t=t.replace("import OrbitEight","import OrbitEight\nimport Mathlib.Tactic.FinCases")
    fragment+="\n"+(HERE/"NumberingFragment.txt").read_text(encoding="utf-8")
    p.write_text(t+"\n-- ACTIVE GRAM\n"+fragment,encoding="utf-8")
if __name__=="__main__":main()

