"""Encode archived rational trees. Every block inherits the capacities from its parent's bisection."""
from fractions import Fraction
from third_catalogue import SUITE
from third_tetrahedra import tree
from third_lines import vec

def render(mask,max_leaves=4):
    sites,top=tree(mask);n=len(sites);pref=f"Rigidity_Tetra{mask}";ns=f"SparseHalfSuite.ChvatalModel.Supports.Tet{mask}"
    outputs={}
    def mod(name,imports,body,lemmas):
        outputs[name]="\n".join([*("import "+s for s in imports),"open SparseHalfSuite.ChvatalModel.Tetra","namespace "+ns,"",
           *body,"","end "+ns,*("#print axioms "+ns+"."+s for s in lemmas)])+"\n"
    def extent(t):return 1 if "profiles" in t else sum(map(extent,t["children"]))
    def code(t):
        if "profiles" in t:
            return ".leaf "+vec(vec("("+str(Fraction(x))+")" for x in h) for h in t["profiles"])
        a,b=t["edge"];l,r=t["children"]
        return f".split {a} {b} ({code(l)}) ({code(r)})"
    nodes=[("",top)]
    for path,t in nodes:
        if extent(t)>max_leaves:
            nodes.extend((path+str(i),kid) for i,kid in enumerate(t["children"]))
    def key(path):return "r"+path
    def caps(path):return "root" if not path else "corners_"+key(path)
    body=[]
    for path,t in nodes:
        if extent(t)>max_leaves:
            a,b=t["edge"]
            for k,(i,j) in enumerate(((a,b),(b,a))):
                body.append(f"def {caps(path+str(k))} : Fin 4→Fin {n}→ℚ := halfSplitQ {i} {j} {caps(path)}")
    base=pref+"Vertices"
    # The constant declarations have a genuine arithmetic invariant of their own.
    body.extend(["","theorem root_normalized : ∀ i,(∑ j,root i j)=1 := by decide +kernel"])
    mod(base,[pref+"Frame","Rigidity_TetraDecision"],body,["root_normalized"])
    batches=[]
    for path,t in nodes:
        if extent(t)>max_leaves:continue
        k=key(path);module=pref+"Block"+k
        batches.append(module)
        ls=[f"def tree_{k} : ProfileTree (Fin {n}) := {code(t)}",
            f"theorem check_{k} : (tree_{k}).check E {caps(path)}=true := by decide +kernel",
            f"theorem valid_{k} : (tree_{k}).Valid E {caps(path)} := ((tree_{k}).check_iff E _).mp check_{k}"]
        mod(module,[base],ls,["check_"+k,"valid_"+k])
    body=[]
    obligations=[]
    for path,t in reversed(nodes):
        if extent(t)<=max_leaves:continue
        k=key(path);a,b=t["edge"]
        body.extend([f"def tree_{k} : ProfileTree (Fin {n}) := .split {a} {b} tree_{k}0 tree_{k}1",
                     f"theorem valid_{k} : (tree_{k}).Valid E {caps(path)} := ⟨by decide,valid_{k}0,valid_{k}1⟩"])
        obligations.append("valid_"+k)
    body.extend(["",f"theorem certified_orbit : OrbitBound {mask} (23/1152) := tree_bound tree_r valid_r"])
    mod(pref+"Certified",[pref+"Bound",*batches],body,obligations+["certified_orbit"])
    return outputs

if __name__=="__main__":
    import sys
    for m in (9,13):
        for name,src in render(m).items():
            if not sys.argv[1:] or name in sys.argv[1:]:
                (SUITE/"lean_suite"/(name+".lean")).write_text(src,encoding="utf-8",newline="\n")
