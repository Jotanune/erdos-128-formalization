from coverage_jobs import *
from collections import defaultdict
def assemble():
    rec=json.loads((P/"job_state.json").read_bytes());assert not rec["todo"]
    levels=defaultdict(list)
    for b in sorted(rec["done"],key=lambda x:(x[0],x[1],x[2])):levels[b[:2] if isinstance(b,tuple) else tuple(b[:2])].append(b)
    files=[]
    for (side,n),segs in sorted(levels.items()):
        f=f"CataloguePass{side}{n}";files.append(f)
        lines=[f"import {key(x)}" for x in segs]+["import CoverageGlue","namespace HybridFiniteLift.Catalogue","set_option maxRecDepth 200000","set_option maxHeartbeats 0"]
        member=lambda e:statement(side,n,e)
        def combine(sub):
            if len(sub)==1:return "ok"+key(sub[0])
            k=len(sub)//2;left=sub[:k];right=sub[k:];a=left[0][2];l=sum(x[3] for x in left);u=sum(x[3] for x in right);assert a+l==right[0][2]
            lhs=combine(left);rhs=combine(right);nm=f"merge{side}{n}_{a}_{l+u}"
            lines.append(f"private theorem {nm} : ∀ j : Fin {l+u}, {member(str(a)+'+j.val')} :=\n  joinRange (P := fun i => {member('i')}) {a} {l} {u} {lhs} {rhs}")
            return nm
        tg=combine(segs);nm=f"tables{n}" if side=="K" else "valid8"
        lines.append(f"theorem {nm} (i : Fin {sizes[n]}) : {member('i.val')} := by\n  simpa only [Nat.zero_add] using {tg} i")
        lines+=["end HybridFiniteLift.Catalogue","#print axioms HybridFiniteLift.Catalogue."+nm]
        (P/(f+".lean")).write_text("\n".join(lines)+"\n",encoding="utf-8")
    top=[f"import {m}" for m in files]+["import Prices243","namespace HybridFiniteLift.Catalogue","set_option maxRecDepth 200000","set_option maxHeartbeats 0"]
    last="empty_covered"
    for n in range(8):
        top.append(f"theorem covered{n+1} : Covers {n+1} hosts{n+1} :=\n  induction_step {last} (fun i => ⟨programs{n}.getD i.val #[], tables{n} i⟩)")
        last=f"covered{n+1}"
    top+=['''
def representative (i : Fin 410) : TFGraph Positions :=
  decode 8 (hosts8.getD i.val 0) (valid8 i)

theorem represents (g : TFGraph Positions) : Nonempty (CatalogueWitness representative g) := by
  obtain ⟨i,p,h⟩ := covered8 g
  exact ⟨⟨⟨i.val,i.isLt⟩,p,graph_ext h⟩⟩

noncomputable def witness (g : TFGraph Positions) : CatalogueWitness representative g :=
  Classical.choice (represents g)

theorem finite_certificate_243 {V : Type*} [Fintype V] (w : V → ℝ)
    (hw : ∀ v, 0 ≤ w v) (one : ∑ v, w v = 1) (g : TFGraph V)
    (row : TFGraph Positions → ℝ)
    (priced : ∀ h, orbit8 row (representative h) = C243.price h) :
    expectation Positions w (fun x => row (induced g x)) < 0 :=
  C243.finite_certificate w hw one g representative witness row priced

end HybridFiniteLift.Catalogue
#print axioms HybridFiniteLift.Catalogue.represents
#print axioms HybridFiniteLift.Catalogue.finite_certificate_243
''']
    (P/"Coverage243.lean").write_text("\n".join(top),encoding="utf-8")
    print(" ".join(["CoverageGlue"]+files+["Coverage243"]))
if __name__=="__main__":assemble()

