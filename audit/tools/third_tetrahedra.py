"""Replay the affine bisections and every physical profile and polar on the two tetrahedra."""
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations_with_replacement
from zipfile import ZipFile
import json
from third_catalogue import SUITE, PACKS, graphs

HASHES = {9:"35d8b07995b3d43e42e3d83a452bfdc7af4b4b3064ad1f096c3fdc09f608d6a3",
          13:"921725dcf5235a88893b3a246751b68217b22b94d4d20ae7f31a4cf2f12c9b89"}
def root_capacity(mask,sites):
    if mask==9:
        rules=[([0],(3,0,0,0)),([7],(0,3,0,0)),([1,17],(0,3,2,2)),([2,9],(0,0,2,2)),
               ([4,13,15],(0,3,2,0)),([6,10,19],(3,0,0,2)),([8,16],(3,0,2,2))]
    else:
        rules=[([0],(3,0,0,0)),([5],(0,3,0,0)),([4,7,13,15],(0,0,3,0)),([1,17],(0,0,3,2)),
               ([2],(0,3,0,2)),([6],(3,0,0,2)),([9],(0,0,0,2)),([8,10,16,19],(3,3,0,2))]
    matrix={i:v for group,v in rules for i in group}
    assert sorted(matrix)==sites
    return tuple(tuple(Q(matrix[i][j],18) for i in sites) for j in range(4))

def tree(mask):
    name=f"exchange_r13_h11_mask{mask}_certificate.json"
    with ZipFile(PACKS/"lote-0036.zip") as pack:raw=pack.read(name)
    assert sha256(raw).hexdigest()==HASHES[mask]
    data=json.loads(raw)
    assert data["mask"]==mask
    return data["S"],data["tree"]

def leaves(node,vertices):
    if set(node)=={"profiles"}:
        yield vertices,node["profiles"]
        return
    assert set(node)=={"edge","children"} and len(node["children"])==2
    i,j=node["edge"]
    assert 0<=i<j<4
    mid=tuple((a+b)/2 for a,b in zip(vertices[i],vertices[j]))
    for k,sub in zip((i,j),node["children"]):
        yield from leaves(sub,vertices[:k]+(mid,)+vertices[k+1:])

def replay():
    models=graphs();pats=models[11][1]
    result={}
    for mask,limit in [(9,41),(13,73)]:
        sites,node=tree(mask)
        base=root_capacity(mask,sites)
        assert all(min(w)>=0 and sum(w)==1 for w in base)
        edges=[(i,j) for i in range(len(sites)) for j in range(i) if set(pats[sites[i]]).isdisjoint(pats[sites[j]])]
        count=0;worst=Q(0)
        for corners,strings in leaves(node,base):
            profiles=[list(map(Q,h)) for h in strings]
            assert len(profiles)==4
            for w,h in zip(corners,profiles):
                assert len(w)==len(h) and sum(h)==Q(1,2) and all(0<=v<=cap for v,cap in zip(h,w))
            for a,b in combinations_with_replacement(profiles,2):
                value=sum(a[i]*b[j]+a[j]*b[i] for i,j in edges)/2
                assert value<=Q(23,1152)
                worst=max(worst,value)
            count+=1
        assert count==limit
        result[str(mask)]={"sha256":HASHES[mask],"leaves":count,"polars":10*count,"largest_polar":str(worst)}
    return result

def appendix():
    result={}
    for mask in HASHES:
        sites,node=tree(mask)
        result[str(mask)]={"sites":sites,"root_capacities":[list(map(str,w)) for w in root_capacity(mask,sites)],"tree":node}
    return result

if __name__=="__main__":
    result=replay()
    (SUITE/"build/third-tetrahedra.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    data=json.dumps(appendix(),separators=(",",":"))+"\n"
    for language in ("en","es"):
        path=SUITE/"companions/companion_02_rigidity"/language/"anc/half-tetrahedra.json"
        path.write_text(data,encoding="utf-8",newline="\n")
    print(result)
