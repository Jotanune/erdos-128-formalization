import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):os.environ[v]="1"
import json,sys
from pathlib import Path
from make_lean_mesh import zdef,bit,bo,pack
from fractions import Fraction as Q
from independent import Intv
here=Path(__file__).parent
chunk=int(sys.argv[1]) if len(sys.argv)>1 else 12
data=json.loads((here/"lean_mesh_data.json").read_text())
leaves=[(Intv(*map(Q,c["x"])),Intv(*map(Q,c["f"])),list(map(Q,c["witness"])) if c["witness"] else None) for c in data["leaves"]]
mods=[]
for j in range(0,len(leaves),chunk):
    name="CheapMeshGroup"+str(j//chunk).zfill(3)
    lines=[zdef(i,*leaves[i]) for i in range(j,min(j+chunk,len(leaves)))]
    lines.append("#print axioms leaf"+str(j))
    (here/(name+".lean")).write_text(pack("import CheapMeshVerify",lines),encoding="utf-8");mods.append(name)
steps=[]
def assemble(tree,x,f):
    if tree[0]=="leaf":return "leaf"+str(tree[1])
    typ,v,l,r=tree;v=Q(v)
    if typ=="X":left=assemble(l,Intv(x.a,v),f);right=assemble(r,Intv(v,x.b),f)
    else:left=assemble(l,x,Intv(f.a,v));right=assemble(r,x,Intv(v,f.b))
    key="branch"+str(len(steps))
    prov="Box.split"+typ+" _ "+bit(v)+" "+left+" "+right
    steps.append("theorem "+key+": "+bo(x,f)+".closed := "+prov)
    return key
root=assemble(data["tree"],Intv(Q(39,100),Q(41,100)),Intv(0,1))
steps+=["theorem impossible (m:Model) : False := by",
        "  apply "+root+" m","  · constructor <;> norm_num [Iv.has] <;> first | exact m.xl | exact m.xh",
        "  · constructor <;> norm_num [Iv.has] <;> first | exact m.fl | exact m.fh",
        "#print axioms impossible"]
(here/"CheapMeshClosed.lean").write_text(pack("\n".join("import "+s for s in mods),steps),encoding="utf-8")
(here/"CheapDiscountEndpoint.lean").write_text("""import CheapMeshClosed
open Finset R3Spectral
namespace CheapDiscount
open SparseHalfSuite SparseHalfSuite.Cuts SparseHalfSuite.Minimum SparseHalfSuite.PathStructure SparseHalfSuite.DegreeReduction SparseHalfSuite.Deletion
variable {I : Type} [Fintype I] [DecidableEq I]

theorem inexpensive_cut_bound (E:I→I→Prop) [DecidableRel E] (sy:Symmetric E)
    (ir:Irreflexive E) (tf:TriangleFree E) {w:V I} (hw:capacities w)
    (Z:Finset I) (cheap:insideCost (matrixOf E) w Z≤1/25) :
    beta (matrixOf E) w < (2397/100000:ℝ) := by
  by_contra! h
  obtain ⟨m⟩:=model_of_counterexample E sy ir tf hw Z cheap h
  exact Mesh.Computed.impossible m

end CheapDiscount
#print axioms CheapDiscount.inexpensive_cut_bound
""",encoding="utf-8")
(here/"mesh_modules.json").write_text(json.dumps(mods+["CheapMeshClosed","CheapDiscountEndpoint"],indent=2))
print(len(mods),len(leaves),len(steps))

