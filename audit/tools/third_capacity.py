"""Derive the two capacity tetrahedra on every admissible positive support."""
from fractions import Fraction as Q
from third_catalogue import SUITE, graphs
from third_tetrahedra import root_capacity, tree
from third_lines import add, combination, vec, fs

def pair_columns(mask,labels):
    def coefficient(i):
        if i in (0,6):return (1,0,0,0)
        if i in (2,5):return (0,1,0,0)
        if i in (7,13):return (0,0,1,0)
        if i in (9,12):return (0,0,0,1)
        if i in (1,4,15,17):return (0,0,1,1)
        assert i in (8,10,16,19)
        return (1,1,0,0)
    return tuple(tuple(Q(coefficient(i)[2 if mask==5 and k==3 else k],6) for i in labels) for k in range(4))

def render(masks=(9,13,5,45)):
    model,patterns=graphs()[11]
    core={patterns.index(tuple(n)) for n in model}
    outputs={}
    for mask in masks:
        if mask in (9,13):
            labels,_=tree(mask);base=root_capacity(mask,labels)
        else:
            labels=sorted(core|({2,5,9,12} if mask==45 else {2,5}));base=pair_columns(mask,labels)
        n=len(labels);idx=labels.index
        adj=[[j for j,y in enumerate(labels) if set(patterns[x]).isdisjoint(patterns[y])] for x in labels]
        ns=f"SparseHalfSuite.ChvatalModel.Supports.Tet{mask}"
        pref=f"Rigidity_Tetra{mask}"
        def mod(tag,imports,body,lemmas):
            outputs[pref+tag]="\n".join([*("import "+s for s in imports),"open Finset R3Spectral","namespace "+ns,"open SparseHalfSuite.ChvatalModel.Tetra","noncomputable section","",
                *body,"","end","end "+ns,*("#print axioms "+ns+"."+s for s in lemmas)])+"\n"
        rows=[add([f"w {k}" for k in nb]) for nb in adj]
        def rat(x):return str(x) if x.denominator==1 else f"({x})"
        e0=[Q(0)]*n
        prop=(f"∀ i j : Fin {n},j∈near i ↔ i∈near j")
        regular=[int(i in core) for i in labels] if mask in (9,13) else [int(6*sum(base[k][i] for k in range(4 if mask==45 else 3))) for i in range(n)]
        ls=[f"def label : Fin {n}→Fin 20 := {vec(labels)}",f"def near : Fin {n}→Finset (Fin {n}) := {vec(map(fs,adj))}",
            f"def E (i j : Fin {n}) := decide (j∈near i)",f"def regZ : Fin {n}→ℕ := {vec(regular)}",
            f"def root : Fin 4→Fin {n}→ℚ := {vec(vec(map(rat,w)) for w in base)}","",
            "theorem adjacency : (∀ i j,label i=label j → i=j) ∧",
            f"    (∀ i,i∈active {mask} ↔ ∃ k,label k=i) ∧ (∀ i j,E i j=graph (label i) (label j)) ∧",
            "    (∀ i j,E i j=E j i) ∧ ∀ i,3*loadRow E regZ i=∑ j,regZ j := by decide +kernel","",
            f"theorem row_sum (w : V (Fin {n})) (i : Fin {n}) : row (massMatrix E) w i=∑ j∈near i,w j := by",
            "  have eq : univ.filter (fun j=>j∈near i)=near i := by ext j;simp",
            "  unfold row;rw [←eq];simp only [Finset.sum_filter]",
            "  apply sum_congr rfl;intro j _;by_cases h:j∈near i <;> simp [massMatrix,E,h]","",
            f"theorem rows (w : V (Fin {n})) : ∀ i,row (massMatrix E) w i={vec(rows)} i := by",
            "  intro i;rw [row_sum];fin_cases i"]
        for i,nb in enumerate(adj):
            sm=[f"sum_insert (by decide : ({j}:Fin {n})∉({fs(nb[k+1:])} : Finset (Fin {n})))" for k,j in enumerate(nb[:-1])]
            ls+=[f"  · change (∑ j∈{fs(nb)},w j)={rows[i]}","    simp only ["+",".join(sm+["sum_singleton"])+"]"]
        mod("Frame",["Rigidity_SupportCoreRows","Rigidity_TetraTree"],ls,["adjacency","row_sum","rows"])
        # Each coordinate below is affine in the entries of w.
        def single(a,co=1):
            v=e0.copy()+[Q(0)];v[idx(a)]=Q(co);return v
        def slack(a):
            k=idx(a);return [Q(3,2) if j in adj[k] else Q(0) for j in range(n)]+[Q(-1,2)]
        if mask==9:
            coords=[single(0),single(7),slack(2),slack(9)]
            raw=[f"w {idx(0)}",f"w {idx(7)}",f"(3/2)*({rows[idx(2)]}-1/3)",f"(3/2)*({rows[idx(9)]}-1/3)"]
        elif mask==13:
            coords=[single(0),single(5),single(7),single(9,Q(3,2))]
            raw=[f"w {idx(0)}",f"w {idx(5)}",f"w {idx(7)}",f"(3/2)*w {idx(9)}"]
        else:
            use=[0,2,7,9 if mask==45 else None]
            coords=[single(i) if i is not None else e0+[Q(0)] for i in use]
            raw=[f"w {idx(i)}" if i is not None else "0" for i in use]
        good=labels if mask in (5,45) else sorted(core|({2,5} if mask==13 else set()))
        eqrows=[[Q(int(j in adj[idx(i)])) for j in range(n)]+[Q(-1,3)] for i in good]
        def lc(target):
            cs=combination(eqrows,target)
            return "linear_combination "+" + ".join(f"({v}) * h{i}" for i,v in zip(good,cs) if v) if any(cs) else "ring"
        ls=[f"def coord (w : V (Fin {n})) : V (Fin 4) := {vec('6*('+s+')' for s in raw)}","",
            f"theorem parameterize (w : V (Fin {n})) (hw : capacities w) (low : ∀ i,1/3≤row (massMatrix E) w i) :",
            "    capacities (coord w) ∧ mix (coord w) (fun k i=>(root k i:ℝ))=w := by",
            "  have flat:=regulator_core_rows E regZ adjacency.2.2.2.1 adjacency.2.2.2.2 w hw low"]
        for i in (labels if mask in (5,45) else sorted(core)):
            ls+=[f"  have h{i}:=flat ({idx(i)} : Fin {n}) (by decide);rw [rows] at h{i}",
                 f"  change {rows[idx(i)]}=1/3 at h{i}"]
        for i in (sorted(set(labels)-core) if mask in (9,13) else []):
            ls+=[f"  have low{i}:=low ({idx(i)} : Fin {n});rw [rows] at low{i}",f"  change 1/3≤{rows[idx(i)]} at low{i}"]
        if mask==13:
            ls.extend(f"  have h{i} : {rows[idx(i)]}=1/3 := by linarith only [h0,h6,low2,low5]" for i in (2,5))
        ls+=["  constructor","  · constructor","    · intro k;fin_cases k"]
        for k,r in enumerate(raw):
            if k>=2 and mask==9:action=f"exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (sub_nonneg.mpr low{[2,9][k-2]}))"
            elif mask==13 and k==3:action=f"exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (hw.1 {idx(9)}))"
            elif mask==5 and k==3:action="norm_num"
            else:action=f"exact mul_nonneg (by norm_num) (hw.1 {next(i for i,v in enumerate(coords[k][:-1]) if v)})"
            ls+= [f"      · change 0≤6*({r});"+action]
        ls+=["    · simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]",
             "      change "+add([f"(6*({r}))" for r in raw])+"=1",
             "      "+lc([6*sum(x[j] for x in coords)-int(j==n) for j in range(n+1)]),
             "  · funext i;fin_cases i"]
        for i in range(n):
            terms=[f"(6*({r})*(({rat(base[k][i])}:ℚ):ℝ))" for k,r in enumerate(raw)]
            target=[sum(6*base[k][i]*coords[k][j] for k in range(4))-int(i==j) for j in range(n+1)]
            ls+=["    · unfold mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]",
                 "      change "+add(terms)+f"=w {i}", "      push_cast","      "+lc(target)]
        mod("Capacity",[pref+"Frame"],ls,["parameterize"])
        if mask in (5,45):continue
        ls=[f"theorem tree_bound (t : ProfileTree (Fin {n})) (checked : t.Valid E root) : OrbitBound {mask} (23/1152) := by",
            "  apply labelled_bound label E adjacency.1 adjacency.2.1 adjacency.2.2.1",
            "  intro w law low;obtain ⟨prob,eq⟩:=parameterize w law low",
            "  obtain ⟨h,feasible,price⟩:=t.covers E root checked (coord w) prob",
            "  rw [eq] at feasible;exact (beta_le law feasible).trans price"]
        mod("Bound",[pref+"Capacity"],ls,["tree_bound"])
    return outputs

if __name__=="__main__":
    import sys
    for name,src in render().items():
        if sys.argv[1:] and name not in sys.argv[1:]:continue
        (SUITE/"lean_suite"/(name+".lean")).write_text(src,encoding="utf-8",newline="\n")
