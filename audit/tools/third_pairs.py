"""The two explicit purchases on the sixteen-pattern tetrahedron and its fourteen-site face."""
from fractions import Fraction as Q
from third_catalogue import SUITE, graphs
from third_capacity import pair_columns
from third_lines import vec, add
from itertools import product

def render():
    model,pat=graphs()[11];core={pat.index(tuple(n)) for n in model}
    S=sorted(core|{2,5,9,12});small=sorted(core|{2,5})
    e=lambda i,j:set(pat[i]).isdisjoint(pat[j])
    roots=pair_columns(45,S)
    ns="SparseHalfSuite.ChvatalModel.Supports.Tet45"
    outputs={}
    def mod(name,imports,body,lemmas):
        outputs["Rigidity_Paired"+name]="\n".join([*("import "+s for s in imports),"open Finset R3Spectral","namespace "+ns,"open SparseHalfSuite.ChvatalModel.Tetra","noncomputable section","",
            *body,"","end","end "+ns,*("#print axioms "+ns+"."+s for s in lemmas)])+"\n"
    def fmt(x):return str(Q(x).numerator) if Q(x).denominator==1 else f"({x})"
    def matrix(v):return vec(vec(fmt(x) for x in row) for row in v)
    # The images are in increasing order of the sixteen original pattern labels.
    swaps=[[2,4,0,1,6,5,7,8,12,16,9,13,17,10,15,19],
           [0,1,5,17,2,6,9,10,7,8,13,12,15,19,4,16],
           [7,8,9,10,12,13,0,1,2,4,5,6,19,17,16,15]]
    perms=[];coords=[];keys={}
    for exchange,first,second in product((False,True),repeat=3):
        v=list(range(16));c=list(range(4))
        for flag,swap,role in [(exchange,swaps[2],[2,3,0,1]),(first,swaps[0],[1,0,2,3]),(second,swaps[1],[0,1,3,2])]:
            if flag:
                v=[v[S.index(j)] for j in swap];c=[c[j] for j in role]
        assert all(roots[k][j]==roots[c[k]][v[j]] for k in range(4) for j in range(16))
        assert all(e(S[i],S[j])==e(S[v[i]],S[v[j]]) for i in range(16) for j in range(16))
        keys[exchange,first,second]=len(perms);perms.append(v);coords.append(c)
    inv=lambda ls:[[p.index(i) for i in range(len(p))] for p in ls]
    ls=[f"def reorderSite : Fin 8→Fin 16→Fin 16 := {matrix(perms)}",f"def undoSite : Fin 8→Fin 16→Fin 16 := {matrix(inv(perms))}",
        f"def reorderMass : Fin 8→Fin 4→Fin 4 := {matrix(coords)}",f"def undoMass : Fin 8→Fin 4→Fin 4 := {matrix(inv(coords))}","",
        "theorem inverse_tables : (∀ k i,undoSite k (reorderSite k i)=i) ∧ (∀ k i,reorderSite k (undoSite k i)=i) ∧",
        "    (∀ k j,undoMass k (reorderMass k j)=j) ∧ ∀ k j,reorderMass k (undoMass k j)=j := by decide +kernel","",
        "theorem invariants : (∀ k i j,E (reorderSite k i) (reorderSite k j)=E i j) ∧",
        "    (∀ k j i,root (reorderMass k j) (reorderSite k i)=root j i) ∧",
        "    (∀ j i,0≤root j i) ∧ ∀ j,(∑ i,root j i)=1 := by decide +kernel","",
        "def sitePerm (k : Fin 8) : Fin 16≃Fin 16 := ⟨_,_,inverse_tables.1 k,inverse_tables.2.1 k⟩",
        "def massPerm (k : Fin 8) : Fin 4≃Fin 4 := ⟨_,_,inverse_tables.2.2.1 k,inverse_tables.2.2.2 k⟩","",
        "theorem sorted (q : V (Fin 4)) : ∃ k : Fin 8,let a:=q∘reorderMass k;",
        "    a 1≤a 0 ∧ a 3≤a 2 ∧ a 0+a 1≤a 2+a 3 := by",
        "  by_cases order : q 0+q 1≤q 2+q 3"]
    for exchange in (False,True):
        a,b,c,d=([2,3,0,1] if exchange else [0,1,2,3])
        ls.append(f"  · by_cases fst : q {b}≤q {a}")
        for first in (False,True):
            ls.append(f"    · by_cases snd : q {d}≤q {c}")
            for second in (False,True):
                i=keys[exchange,first,second];u,v,w,z=coords[i]
                ls.extend([f"      · refine ⟨{i},?_⟩",f"        change q {v}≤q {u} ∧ q {z}≤q {w} ∧ q {u}+q {v}≤q {w}+q {z}",
                           "        exact ⟨by linarith only [fst],by linarith only [snd],by linarith only [order]⟩"])
    mod("Symmetry",["Rigidity_Tetra45Frame"],ls,["inverse_tables","invariants","sorted"])
    ls=["def weights (q : V (Fin 4)) := mix q (realCorners root)","",
        "theorem weights_law {q : V (Fin 4)} (law : capacities q) : capacities (weights q) := by",
        "  apply physical_mix q law;intro k;constructor",
        "  · intro j;exact Rat.cast_nonneg.mpr (invariants.2.2.1 k j)",
        "  · have eq:=congrArg (fun z : ℚ=>(z:ℝ)) (invariants.2.2.2 k);push_cast at eq;exact eq","",
        "theorem reindexed (k : Fin 8) (q : V (Fin 4)) : weights (q∘reorderMass k)=weights q∘reorderSite k := by",
        "  funext j",
        "  have bill:=(massPerm k).sum_comp (fun i=>q i*(root i (reorderSite k j):ℝ))",
        "  change (∑ i,q (reorderMass k i)*(root (reorderMass k i) (reorderSite k j):ℝ))=_ at bill",
        "  simp only [invariants.2.1] at bill;exact bill","",
        "theorem reorder_cost (k : Fin 8) {q : V (Fin 4)} (law : capacities q) :",
        "    beta (massMatrix E) (weights (q∘reorderMass k))=beta (massMatrix E) (weights q) := by",
        "  rw [reindexed];have bill:=Cuts.relabel_beta (sitePerm k) (massMatrix E) (weights_law law)",
        "  have eq : (fun i j=>massMatrix E (sitePerm k i) (sitePerm k j))=massMatrix E := by",
        "    funext i j;unfold massMatrix;change (if E (reorderSite k i) (reorderSite k j) then (1:ℝ) else 0)=_;rw [invariants.1]",
        "  rw [eq] at bill;exact bill"]
    mod("Relabel",["Rigidity_PairedSymmetry","Rigidity_TetraMixture"],ls,["weights_law","reindexed","reorder_cost"])
    held1={0,2,5,6,4,15,17};held2={0,1,2,4,9,13,16,19}
    F1=tuple(tuple(roots[k][j] if v in held1 else Q(int(k<2),6) if v==1 else Q(0) for j,v in enumerate(S)) for k in range(4))
    F2=tuple(tuple(roots[k][j] if v in held2 else Q(0) for j,v in enumerate(S)) for k in range(4))
    for label, h, formula in [("First",F1,"(q 2/6+q 3/6)*(q 0/6+q 1/6+q 2/6+q 3/6)"),
                              ("Second",F2,"(q 1/6)*(q 0/6+q 1/6)+2*(q 0/6+q 1/6)*(q 2/6+q 3/6)+(q 3/6)*(q 2/6+q 3/6)")]:
        nm="offer"+label
        bill=[[sum(h[k][i]*h[l][j] for i in range(16) for j in range(16) if e(S[i],S[j])) for l in range(4)] for k in range(4)]
        ls=[f"def {nm} : Fin 4→Fin 16→ℚ := {matrix(h)}",f"def polar{label} : Fin 4→Fin 4→ℚ := {matrix(bill)}","",
            f"theorem polar_{label} : (∀ k l,polarQ E ({nm} k) ({nm} l)=polar{label} k l) ∧",
            f"    (∀ k,(∑ j,{nm} k j)=1/2) ∧ ∀ k j,0≤{nm} k j := by decide +kernel","",
            f"theorem price_{label} (q : V (Fin 4)) : energy (massMatrix E) (mix q (realCorners {nm}))={formula} := by",
            f"  rw [mixture_energy E q {nm} polar{label} polar_{label}.1]",
            "  simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]",
            "  change "+add([add([f"(q {i}*q {j}*(({fmt(bill[i][j])}:ℚ):ℝ))" for j in range(4)]) for i in range(4)])+"/2=_",
            "  push_cast;ring"]
        mod("Price"+label,["Rigidity_PairedRelabel"],ls,["polar_"+label,"price_"+label])
    special=S.index(1)
    ls=["theorem coordinate_tests : (∀ j : Fin 16,j="+str(special)+" ∨ ∀ k,offerFirst k j≤root k j) ∧",
        "    ∀ j k,offerSecond k j≤root k j := by decide +kernel","",
        "theorem mean_hand (h : Fin 4→Fin 16→ℚ) (q : V (Fin 4)) (prob : capacities q)",
        "    (half : ∀ k,(∑ i,h k i)=1/2) (pos : ∀ k i,0≤h k i)",
        "    (cap : ∀ i,mix q (realCorners h) i≤weights q i) : mix q (realCorners h)∈halves (weights q) := by",
        "  constructor",
        "  · intro j;exact ⟨sum_nonneg (fun k _=>mul_nonneg (prob.1 k) (Rat.cast_nonneg.mpr (pos k j))),cap j⟩",
        "  · have halfR (k : Fin 4) : (∑ j,realCorners h k j)=1/2 := by",
        "      have eq:=congrArg (fun z : ℚ=>(z:ℝ)) (half k);push_cast at eq;exact eq",
        "    unfold mix;rw [Finset.sum_comm];simp_rw [←mul_sum,halfR];rw [←sum_mul,prob.2,one_mul]","",
        "theorem coordinate_cap (q : V (Fin 4)) (prob : capacities q) (h : Fin 4→Fin 16→ℚ) (j : Fin 16)",
        "    (upper : ∀ k,h k j≤root k j) : mix q (realCorners h) j≤weights q j :=",
        "  sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left (Rat.cast_le.mpr (upper k)) (prob.1 k))","",
        "theorem purchases (q : V (Fin 4)) (prob : capacities q) (order : q 0+q 1≤q 2+q 3) :",
        "    mix q (realCorners offerFirst)∈halves (weights q) ∧ mix q (realCorners offerSecond)∈halves (weights q) := by",
        "  constructor","  · apply mean_hand _ _ prob polar_First.2.1 polar_First.2.2",
        "    intro j;rcases coordinate_tests.1 j with h|h",
        "    · subst j;unfold weights mix;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero]",
        "      change "+add([f"(q {k}*(({fmt(F1[k][special])}:ℚ):ℝ))" for k in range(4)])+"≤"+add([f"(q {k}*(({fmt(roots[k][special])}:ℚ):ℝ))" for k in range(4)]),
        "      push_cast;linarith only [order]",
        "    · exact coordinate_cap q prob _ j h",
        "  · exact mean_hand _ _ prob polar_Second.2.1 polar_Second.2.2 (fun j=>coordinate_cap q prob _ j (coordinate_tests.2 j))","",
        "theorem ordered_bound (q : V (Fin 4)) (prob : capacities q) (first : q 1≤q 0) (second : q 3≤q 2)",
        "    (order : q 0+q 1≤q 2+q 3) : beta (massMatrix E) (weights q)≤17/864 := by",
        "  obtain ⟨a,b⟩:=purchases q prob order",
        "  have A:=(beta_le (weights_law prob) a).trans_eq (price_First q)",
        "  have B:=(beta_le (weights_law prob) b).trans_eq (price_Second q)",
        "  have sum:=prob.2;simp only [Fin.sum_univ_succ,univ_eq_empty,sum_empty,add_zero] at sum",
        "  change q 0+(q 1+(q 2+q 3))=1 at sum",
        "  have mass : q 0/6+q 1/6+q 2/6+q 3/6=1/6 := by linarith only [sum]",
        "  rw [mass,one_div,←div_eq_mul_inv] at A",
        "  exact (le_min A B).trans (sorted_price _ _ _ _ (div_nonneg (prob.1 0) (by norm_num))",
        "    (div_nonneg (prob.1 1) (by norm_num)) (div_nonneg (prob.1 2) (by norm_num)) (div_nonneg (prob.1 3) (by norm_num)) mass",
        "    (by linarith only [first]) (by linarith only [second]))"]
    mod("Purchases",["Rigidity_PairedPriceFirst","Rigidity_PairedPriceSecond"],ls,
        ["coordinate_tests","mean_hand","coordinate_cap","purchases","ordered_bound"])
    ls=["theorem paired_tetrahedron (q : V (Fin 4)) (prob : capacities q) : beta (massMatrix E) (weights q)≤17/864 := by",
        "  obtain ⟨k,first,second,order⟩:=sorted q",
        "  have newLaw : capacities (q∘reorderMass k) := ⟨fun i=>prob.1 _,((massPerm k).sum_comp q).trans prob.2⟩",
        "  exact (reorder_cost k prob).symm.trans_le (ordered_bound _ newLaw first second order)","",
        "theorem paired_orbit : OrbitBound 45 (17/864) := by",
        "  apply labelled_bound label E adjacency.1 adjacency.2.1 adjacency.2.2.1;intro w law low",
        "  obtain ⟨p,eq⟩:=parameterize w law low;exact eq ▸ paired_tetrahedron (coord w) p"]
    mod("Bound",["Rigidity_PairedPurchases","Rigidity_Tetra45Capacity"],ls,["paired_tetrahedron","paired_orbit"])
    embed=[S.index(i) for i in small]
    ls=["open Minimum","",f"def fromFace : Fin 14→Fin 16 := {vec(embed)}","",
        "theorem face_data : (∀ i j,Tet5.E i j=E (fromFace i) (fromFace j)) ∧",
        "    ∀ k : Fin 4,k≠3 → ∀ j : Fin 16,(∑ i,if fromFace i=j then Tet5.root k i else 0)=root k j := by decide +kernel","",
        "theorem face_push (q : V (Fin 4)) (z : q 3=0) : push fromFace (mix q (realCorners Tet5.root))=weights q := by",
        "  funext j",
        "  have commute (i : Fin 14) : (if fromFace i=j then mix q (realCorners Tet5.root) i else 0)=",
        "      ∑ k,q k*(if fromFace i=j then (Tet5.root k i:ℝ) else 0) := by by_cases h:fromFace i=j <;> simp [h,mix,realCorners]",
        "  unfold push;simp_rw [commute];rw [Finset.sum_comm];simp_rw [←mul_sum]",
        "  change (∑ k,q k*(∑ i,if fromFace i=j then (Tet5.root k i:ℝ) else 0))=∑ k,q k*(root k j:ℝ)",
        "  apply sum_congr rfl;intro k _;by_cases h:k=3",
        "  · subst k;simp [z]","  · have eq:=congrArg (fun a : ℚ=>(a:ℝ)) (face_data.2 k h j)",
        "    push_cast at eq;congr 1;convert eq using 1;apply sum_congr rfl;intro i _;by_cases a:fromFace i=j <;> simp [a]","",
        "theorem face_orbit : OrbitBound 5 (17/864) := by",
        "  apply labelled_bound Tet5.label Tet5.E Tet5.adjacency.1 Tet5.adjacency.2.1 Tet5.adjacency.2.2.1",
        "  intro w law low;obtain ⟨prob,eq⟩:=Tet5.parameterize w law low",
        "  let q:=Tet5.coord w","  have z : q 3=0 := by change 6*(0:ℝ)=0;ring",
        "  have pushed : push fromFace w=weights q := by rw [←eq];exact face_push q z",
        "  have adj : massMatrix Tet5.E=(fun i j=>massMatrix E (fromFace i) (fromFace j)) := by",
        "    funext i j;unfold massMatrix;rw [face_data.1]",
        "  rw [adj,ParityModel.complete_pullback fromFace _ law,pushed];exact paired_tetrahedron q prob"]
    mod("Face",["Rigidity_PairedBound","Rigidity_Tetra5Capacity"],ls,["face_data","face_push","face_orbit"])
    return outputs

if __name__=="__main__":
    for name,src in render().items():
        (SUITE/"lean_suite"/(name+".lean")).write_text(src,encoding="utf-8",newline="\n")
