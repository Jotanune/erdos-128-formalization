"""Write the two one-dimensional Chvátal supports and their exact half proofs."""
from fractions import Fraction
from third_catalogue import SUITE, graphs
from third_colour_tables import fs
from functools import reduce

def vec(items):return "!["+ ",".join(map(str,items))+"]"
def add(xs):return reduce(lambda t,h:f"({h}+{t})",reversed(xs[:-1]),xs[-1])
def combination(rows,target):
    # Express an augmented row in the span using exact elementary row operations.
    basis={}
    for i,initial in enumerate(rows):
        v=list(map(Fraction,initial));c=[Fraction(int(i==j)) for j in range(len(rows))]
        for k in sorted(basis):
            u,b=basis[k];f=v[k]
            if f:
                v=[a-f*d for a,d in zip(v,u)];c=[a-f*d for a,d in zip(c,b)]
        k=next((k for k,x in enumerate(v) if x),None)
        if k is not None:
            pivot=v[k];basis[k]=([x/pivot for x in v],[x/pivot for x in c])
    t=list(map(Fraction,target));coeff=[Fraction(0)]*len(rows)
    for k in sorted(basis):
        v,c=basis[k];s=t[k]
        t=[a-s*b for a,b in zip(t,v)];coeff=[a+s*b for a,b in zip(coeff,c)]
    assert not any(t)
    return coeff

def render():
    model,patterns=graphs()[11]
    core={patterns.index(tuple(n)) for n in model}
    outputs={}
    for mask,extra,hand,param in [(27,{2,3,9,11},{0,1,2,4,6,11,15,17},Fraction(1,18)),
                                  (54,{3,5,11,12},{0,1,3,4,5,13,16,19},Fraction(1,24))]:
        labels=sorted(core|extra)
        adj=[[j for j,y in enumerate(labels) if set(patterns[x]).isdisjoint(patterns[y])] for x in labels]
        ns=f"SparseHalfSuite.ChvatalModel.Supports.Line{mask}"
        prefix=f"Rigidity_ChvatalLine{mask}"
        def mod(tag,imports,ls,names):
            outputs[prefix+tag]="\n".join([*("import "+s for s in imports),"open Finset R3Spectral","namespace "+ns,"noncomputable section","",
                                           *ls,"","end","end "+ns,*("#print axioms "+ns+"."+s for s in names)])+"\n"
        def affine(i):
            if i in extra:return "t"
            if mask==27:return "1/12+t/2" if i in {16,17} else "1/12-t/2"
            return "1/12-t" if i in {1,6,8,13} else "1/12"
        forms=[affine(i) for i in labels]
        terms=[f"({a})" for a in forms]
        handforms=[terms[i] if label in hand else "0" for i,label in enumerate(labels)]
        q=labels.index(min(extra))
        pos=",".join(str(i) for i in labels)
        ls=[f"def label : Fin 16→Fin 20 := {vec(labels)}",f"def near : Fin 16→Finset (Fin 16) := {vec(map(fs,adj))}",
            "def E (i j : Fin 16) := decide (j∈near i)","def Mx (i j : Fin 16) : ℝ := if j∈near i then 1 else 0",
            f"def law (t : ℝ) : V (Fin 16) := {vec(terms)}",f"def hand (t : ℝ) : V (Fin 16) := {vec(handforms)}","",
            "theorem adjacency : (∀ i j,label i=label j → i=j) ∧",
            f"    (∀ i,i∈active {mask} ↔ ∃ k,label k=i) ∧ (∀ i j,E i j=graph (label i) (label j)) ∧",
            "    ∀ i j,j∈near i ↔ i∈near j := by decide +kernel","",
            "theorem matrix_ident : massMatrix E=Mx := by",
            "  funext i j;by_cases h : j∈near i <;> simp [massMatrix,E,Mx,h]","",
            "theorem row_sum (w : V (Fin 16)) (i : Fin 16) : row Mx w i=∑ j∈near i,w j := by",
            "  classical","  have eq : univ.filter (fun j=>j∈near i)=near i := by ext j;simp",
            "  simp only [row,Mx,ite_mul,one_mul,zero_mul,←Finset.sum_filter,eq]","",
            "theorem rows (w : V (Fin 16)) : ∀ i,row Mx w i="+vec([add([f"w {k}" for k in nb]) for nb in adj])+" i := by","  intro i;rw [row_sum];fin_cases i"]
        for nb in adj:
            sm=[f"sum_insert (by decide : ({j}:Fin 16)∉({fs(nb[k+1:])} : Finset (Fin 16)))" for k,j in enumerate(nb[:-1])]
            ls+=[f"  · change (∑ j∈{fs(nb)},w j)={add([f'w {j}' for j in nb])}","    simp only ["+",".join(sm+["sum_singleton"])+"]"]
        mod("Frame",["Rigidity_SupportRestriction"],ls,["adjacency","matrix_ident","row_sum","rows"])
        ls=["theorem fixed_degrees (w : V (Fin 16)) (hw : capacities w) (low : ∀ i,1/3≤row Mx w i) :",
            "    ∀ i,row Mx w i=1/3 := by",
            "  have sym : symm Mx := by intro i j;unfold Mx;simp only [adjacency.2.2.2 i j]",
            f"  let u:=law ({param})","  apply regulator_forces_degrees Mx sym u _ _ _ hw low",
            "  · intro i;fin_cases i <;> norm_num [u,law,Matrix.cons_val_succ,Matrix.cons_val_zero]",
            "  · simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]",
            "    change "+add([a.replace("t",f"({param})") for a in terms])+"=1;norm_num",
            "  · intro i;rw [rows];fin_cases i",*(f"    · change {add([terms[j].replace('t',f'({param})') for j in nb])}=1/3;norm_num" for nb in adj),"",
            f"theorem capacity_line (w : V (Fin 16)) (hw : capacities w) (low : ∀ i,1/3≤row Mx w i) : w=law (w {q}) := by",
            "  have flat:=fixed_degrees w hw low"]
        for i,nb in enumerate(adj):
            ls+=[f"  have h{i}:=flat ({i} : Fin 16);rw [rows] at h{i}",
                 f"  change {add([f'w {j}' for j in nb])}=1/3 at h{i}"]
        ls+=["  funext i;fin_cases i"]
        for i,a in enumerate(forms):
            expr=a.replace("t",f"w {q}")
            slopes={"t":(0,1),"1/12+t/2":(Fraction(1,12),Fraction(1,2)),"1/12-t/2":(Fraction(1,12),Fraction(-1,2)),"1/12-t":(Fraction(1,12),-1),"1/12":(Fraction(1,12),0)}
            offset,slope=slopes[a]
            rows=[[int(k in nb) for k in range(16)]+[Fraction(-1,3)] for nb in adj]
            target=[int(k==i)-slope*int(k==q) for k in range(16)]+[-offset]
            coeff=combination(rows,target)
            action="linear_combination "+" + ".join(f"({v}) * h{k}" for k,v in enumerate(coeff) if v)
            ls += [f"  · change w {i}={expr};"+("rfl" if i==q else action)]
        mod("Degrees",[prefix+"Frame"],ls,["fixed_degrees","capacity_line"])
        ls=["theorem physical_cost (w : V (Fin 16)) (hw : capacities w) (low : ∀ i,1/3≤row Mx w i) :",
            "    beta Mx w≤1/64 := by",f"  let t:=w {q}","  have eq : w=law t:=capacity_line w hw low",
            "  have cap : ∀ i,0≤law t i := fun i=>eq ▸ hw.1 i",
            "  have box : hand t∈halves w := by","    rw [eq];refine ⟨?_,?_⟩","    · intro i;fin_cases i"]
        for i,label in enumerate(labels):
            ls+=["      · "+(f"exact ⟨cap {i},le_rfl⟩" if label in hand else f"exact ⟨le_rfl,cap {i}⟩")]
        ls+=["    · simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]",
             f"      change {add(handforms)}=1/2;ring","  apply (beta_le hw box).trans",
             "  have cost : energy Mx (hand t)=1/64-(t-1/24)^2 := by",
             "    change (∑ i,hand t i*row Mx (hand t) i)/2=_","    simp_rw [rows]",
             "    simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]",
             "    change "+add([f"({handforms[i]}*{add([handforms[j] for j in nb])})" for i,nb in enumerate(adj)])+"/2=1/64-(t-1/24)^2",
             "    ring","  rw [cost];linarith only [sq_nonneg (t-1/24)]","",
             f"theorem orbit_cost : OrbitBound {mask} (1/64) := by",
             "  apply labelled_bound label E adjacency.1 adjacency.2.1 adjacency.2.2.1",
             "  rw [matrix_ident];exact physical_cost"]
        price=["theorem offered_cost (t : ℝ) : energy Mx (hand t)=1/64-(t-1/24)^2 := by",
               "  let f:=hand t"]
        for i,nb in enumerate(adj):
            price.extend([f"  have r{i}:=rows f ({i} : Fin 16)",
                          f"  change row Mx f {i}={add([f'f {j}' for j in nb])} at r{i}"])
        price.extend(["  change (∑ i,f i*row Mx f i)/2=_",
                      "  simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]",
                      "  change "+add([f"(f {i}*row Mx f {i})" for i in range(16)])+"/2=_",
                      "  rw ["+",".join(f"r{i}" for i in range(16))+"]",
                      "  change "+add([f"({handforms[i]}*{add([handforms[j] for j in nb])})" for i,nb in enumerate(adj)])+"/2=1/64-(t-1/24)^2",
                      "  ring"])
        mod("Price",[prefix+"Frame"],price,["offered_cost"])
        a=ls.index("  have cost : energy Mx (hand t)=1/64-(t-1/24)^2 := by")
        b=ls.index("  rw [cost];linarith only [sq_nonneg (t-1/24)]")
        ls[a:b+1]=["  rw [offered_cost];linarith only [sq_nonneg (t-1/24)]"]
        feasibility=["theorem offered_half (t : ℝ) (cap : ∀ i,0≤law t i) : hand t∈halves (law t) := by",
                     "  constructor","  · intro i;fin_cases i"]
        for i,label in enumerate(labels):
            a=terms[i]
            feasibility.append(f"    · change 0≤{handforms[i]} ∧ {handforms[i]}≤{a}")
            feasibility.append("      exact "+(f"⟨cap ({i}:Fin 16),le_rfl⟩" if label in hand else f"⟨le_rfl,cap ({i}:Fin 16)⟩"))
        feasibility+=["  · simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]",
                      f"    change {add(handforms)}=1/2;ring"]
        mod("Half",[prefix+"Frame"],feasibility,["offered_half"])
        ls=["theorem physical_cost (w : V (Fin 16)) (hw : capacities w) (low : ∀ i,1/3≤row Mx w i) :",
            "    beta Mx w≤1/64 := by",f"  let t:=w {q}","  have eq : w=law t:=capacity_line w hw low",
            "  have cap (i : Fin 16) : 0≤law t i := (congrFun eq i) ▸ hw.1 i",
            "  have box:=offered_half t cap","  have wh : hand t∈halves w := (congrArg halves eq).symm ▸ box",
            "  exact (beta_le hw wh).trans ((offered_cost t).trans_le (sub_le_self _ (sq_nonneg _)))","",
            f"theorem orbit_cost : OrbitBound {mask} (1/64) := by",
            "  apply labelled_bound label E adjacency.1 adjacency.2.1 adjacency.2.2.1",
            "  rw [matrix_ident];exact physical_cost"]
        mod("Hand",[prefix+"Degrees",prefix+"Price",prefix+"Half"],ls,["physical_cost","orbit_cost"])
    return outputs

if __name__=="__main__":
    for name,src in render().items():
        (SUITE/"lean_suite"/(name+".lean")).write_text(src,encoding="utf-8",newline="\n")
