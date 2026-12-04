import Main_RegionalDistance
import Main_RegionalSections
import Main_RegionalPair
import Rigidity_ExteriorIndependent
open Finset R3Spectral
namespace SparseHalfSuite.TraceCut
open Cuts Minimum PathStructure DegreeReduction FiniteRows
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E] {w : V I}

theorem connected_shore (sy : Symmetric E) (tf : TriangleFree E) (nn : ∀ i,0≤w i)
    {A B X : Finset I} (ab : Disjoint A B) (ax : Disjoint A X)
    (ia : Independent E A) (ib : Independent E B) (con : connectedOn E (A∪B))
    (smallA : value w A≤3/10) (smallB : value w B≤3/10)
    (degree : ∀ i∈A,1/10<value w (traceRow E B i))
    (lo : ∀ i∈A∪B,(value w X-11/500)/2≤value w (traceRow E X i))
    {u v : I} (ua : u∈A) (vb : v∈B) (uv : E u v) (dv : 1/10<value w (traceRow E A v)) :
    energy (matrixOf E) (shore w (A∪traceRow E X v))≤77/5000 := by
  let C := traceRow E X u
  let D := traceRow E X v
  let N := traceRow E A v
  have cd : Disjoint C D := traces_disjoint sy tf X uv
  have ad := ax.mono_right (show D⊆X from filter_subset _ _)
  rw [cost_union sy w ad ia (trace_independent sy tf X v),cross_on_sets]
  have sub (i : I) := mass_mono nn (trace_outside (E:=E) X C D (filter_subset _ _) cd i)
  have short (i : I) (hi : i∈N) : value w (traceRow E D i)≤11/500 := by
    have vi := (mem_filter.mp hi).2
    have diff := trace_step sy tf nn X uv vi
    have a := lo u (mem_union_left _ ua)
    have b := lo v (mem_union_right _ vb)
    change value w (traceRow E X i\C)≤_ at diff
    linarith only [diff,a,b,sub i]
  have long (i : I) (hi : i∈A) : value w (traceRow E D i)≤3*(11/500) := by
    exact (sub i).trans (trace_distance sy tf nn ab ia ib con X (m:=1/10) (ε:=11/500)
      (by norm_num) (by norm_num) (by linarith only [smallB]) degree lo ua hi)
  have cost := weighted_split w (fun i=>value w (traceRow E D i)) nn (filter_subset _ _) short long
  change _≤11/500*value w N+3*(11/500)*(value w A-value w N) at cost
  change (∑ i∈A,w i*value w (traceRow E D i))≤_
  change 1/10<value w N at dv
  linarith only [cost,dv,smallA]

theorem connected_core (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) (hw : capacities w)
    (deg : ∀ i,row (matrixOf E) w i≤919/2500) {X A B : Finset I}
    (ab : Disjoint A B) (xk : Disjoint X (A∪B)) (ia : Independent E A) (ib : Independent E B)
    (con : connectedOn E (A∪B)) (smallA : value w A≤3/10) (smallB : value w B≤3/10)
    (da : ∀ i∈A,1/10<value w (traceRow E B i)) (db : ∀ i∈B,1/10<value w (traceRow E A i))
    (lo : ∀ i∈A∪B,(value w X-11/500)/2≤value w (traceRow E X i))
    {u v : I} (ua : u∈A) (vb : v∈B) (uv : E u v) :
    let z := value w ((X∪(A∪B))ᶜ)
    beta (matrixOf E) w≤77/5000+(919/2500)*(z+11/500)/2 := by
  let C := traceRow E X u
  let D := traceRow E X v
  let P := A∪D
  let Q := B∪C
  let U := (P∪Q)ᶜ
  have ax : Disjoint A X := xk.symm.mono_left (subset_union_left ..)
  have bx : Disjoint B X := xk.symm.mono_left (subset_union_right ..)
  have cx : C⊆X := filter_subset _ _
  have dx : D⊆X := filter_subset _ _
  have cd : Disjoint C D := traces_disjoint sy tf X uv
  have first := connected_shore sy tf hw.1 ab ax ia ib con smallA smallB da lo ua vb uv (db v vb)
  have second := connected_shore sy tf hw.1 ab.symm bx ib ia (by rwa [union_comm]) smallB smallA db
    (by simpa only [union_comm B A] using lo) vb ua (sy uv) (da u ua)
  have pq : Disjoint P Q := disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨ab,ax.mono_right cx⟩,
     disjoint_union_right.mpr ⟨(bx.mono_right dx).symm,cd.symm⟩⟩
  let M := matrixOf E
  have mtf := Deletion.matrix_triangle E sy ir tf
  have nn i j : 0≤M i j := by rcases mtf.entries i j with h|h <;> simp [M,h]
  have split (i : I) : shore w P i+shore w Q i+shore w U i=w i := by
    have eq := congrFun (sections_add w pq) i
    exact (congrArg (fun t : ℝ=>t+shore w U i) eq).trans (congrFun (shore_decomposition w (P∪Q)) i)
  have buy := larger_section mtf.symmetry nn hw (by norm_num : (0:ℝ)≤919/2500) deg
    (shore w P) (shore w Q) (shore w U) (shore_nonneg hw _) (shore_nonneg hw _) (shore_nonneg hw _) split first second
  have old := sum_add_sum_compl (X∪(A∪B)) w
  have now := sum_add_sum_compl (P∪Q) w
  have sumOld : value w X+(value w A+value w B)+value w ((X∪(A∪B))ᶜ)=1 := by
    unfold value;rw [←sum_union ab,←sum_union xk,old,hw.2]
  have sumNew : value w A+value w D+(value w B+value w C)+value w U=1 := by
    unfold value;rw [←sum_union (ax.mono_right dx),←sum_union (bx.mono_right cx)]
    change (∑ i∈P,w i)+(∑ i∈Q,w i)+(∑ i∈U,w i)=1
    rw [←sum_union pq,now,hw.2]
  have a : (value w X-11/500)/2≤value w C := lo u (mem_union_left _ ua)
  have b : (value w X-11/500)/2≤value w D := lo v (mem_union_right _ vb)
  have su : (∑ i,shore w U i)=value w U := by simp [shore,value]
  rw [su] at buy
  dsimp only
  linarith only [a,b,sumOld,sumNew,buy]

theorem connected_budgets {b z : ℝ} (pay : b≤77/5000+(919/2500)*(z+11/500)/2) :
    (z≤27/1000 → b≤122031/5000000) ∧ (z≤3/1000 → b≤3999/200000) := by
  constructor <;> intro h <;> linarith
end
end SparseHalfSuite.TraceCut
#print axioms SparseHalfSuite.TraceCut.connected_shore
#print axioms SparseHalfSuite.TraceCut.connected_core
#print axioms SparseHalfSuite.TraceCut.connected_budgets

