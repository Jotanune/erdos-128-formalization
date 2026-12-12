import Main_RegionalTwoTraces
import Main_RegionalAssignment
import Rigidity_ExteriorIndependent
open Finset R3Spectral
namespace SparseHalfSuite.TraceCut
open Cuts Minimum PathStructure DegreeReduction FiniteRows
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E] {w : V I}

/-- The two-component estimate for the actual half energy on the original capacities. -/
theorem two_core (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) (hw : capacities w)
    (degree : ∀ i,row (matrixOf E) w i≤919/2500) {X A B F G : Finset I}
    (ab : Disjoint A B) (fg : Disjoint F G) (comp : Disjoint (A∪B) (F∪G))
    (xk : Disjoint X ((A∪B)∪(F∪G)))
    (ia : Independent E A) (ib : Independent E B) (if' : Independent E F) (ig : Independent E G)
    (sep : ∀ i∈A∪B,∀ j∈F∪G,¬E i j)
    (da : ∀ i∈A,value w B/2<value w (traceRow E B i))
    (db : ∀ i∈B,value w A/2<value w (traceRow E A i))
    (df : ∀ i∈F,value w G/2<value w (traceRow E G i))
    (dg : ∀ i∈G,value w F/2<value w (traceRow E F i))
    {δ : ℝ} (low : ∀ i∈(A∪B)∪(F∪G),(value w X-δ)/2≤value w (traceRow E X i))
    (band : 3*δ ≤ value w X) (order : value w (F∪G)≤value w (A∪B))
    {u v : I} (ua : u∈A) (vb : v∈B) (uv : E u v) :
    let x := value w X
    let z := value w (X∪((A∪B)∪(F∪G)))ᶜ
    let h := |value w A-value w B|+|value w F-value w G|
    beta (matrixOf E) w≤(1-x-z)*(x+5*δ)/16+(919/2500)*(z+h+δ)/4 := by
  let C := traceRow E X u
  let D := traceRow E X v
  let K := (A∪B)∪(F∪G)
  let z := value w (X∪K)ᶜ
  let s := shore w
  have vA i (hi : i∈A) := low i (mem_union_left _ (mem_union_left _ hi))
  have vB i (hi : i∈B) := low i (mem_union_left _ (mem_union_right _ hi))
  have vF i (hi : i∈F) := low i (mem_union_right _ (mem_union_left _ hi))
  have vG i (hi : i∈G) := low i (mem_union_right _ (mem_union_right _ hi))
  have cd : Disjoint C D := traces_disjoint sy tf X uv
  have cx : C⊆X := filter_subset _ _
  have dx : D⊆X := filter_subset _ _
  have first := overlap_bill sy tf hw.1 da vA vB ua uv
  have second := overlap_bill sy tf hw.1 db vB vA vb (sy uv)
  have f := total_incidence sy tf hw.1 cx dx cd df vG
  have g := total_incidence sy tf hw.1 cx dx cd dg vF
  have unionProfile (i : I) (J L : Finset I) (h : Disjoint J L) : s J i+s L i=s (J∪L) i :=
    congrFun (sections_add w h) i
  have cap (i : I) : s C i+s D i+s A i+s B i+s F i+s G i≤w i := by
    have incl : Disjoint (C∪D) K := xk.mono_left (union_subset cx dx)
    calc
      _ = (s C i+s D i)+((s A i+s B i)+(s F i+s G i)) := by ring
      _ = s ((C∪D)∪K) i := by
        rw [unionProfile i C D cd,unionProfile i A B ab,unionProfile i F G fg,unionProfile i _ _ comp]
        exact unionProfile i _ _ incl
      _ ≤ _ := by dsimp only [s,shore];split <;> first | exact le_rfl | exact hw.1 i
  have hs := Deletion.matrix_triangle E sy ir tf
  have nn i j : 0≤matrixOf E i j := by unfold matrixOf;split <;> norm_num
  have cross := cheaper_pair hs.symmetry nn hw (by norm_num : (0:ℝ)≤919/2500) degree
    (s C) (s D) (s A) (s B) (s F) (s G)
    (fun i=>⟨shore_nonneg hw _ i,shore_nonneg hw _ i,shore_nonneg hw _ i,shore_nonneg hw _ i,
      shore_nonneg hw _ i,shore_nonneg hw _ i⟩) cap
    ⟨independent_zero w (trace_independent sy tf X u),independent_zero w (trace_independent sy tf X v),
     independent_zero w ia,independent_zero w ib,independent_zero w if',independent_zero w ig⟩
    ⟨no_bill w (fun i hi j hj=>sep i (mem_union_left _ hi) j (mem_union_left _ hj)),
     no_bill w (fun i hi j hj=>sep i (mem_union_left _ hi) j (mem_union_right _ hj)),
     no_bill w (fun i hi j hj=>sep i (mem_union_right _ hi) j (mem_union_left _ hj)),
     no_bill w (fun i hi j hj=>sep i (mem_union_right _ hi) j (mem_union_right _ hj))⟩
  have all : value w X+(value w A+value w B+(value w F+value w G))+z=1 := by
    dsimp [z,K,value]
    rw [←sum_union ab,←sum_union fg,←sum_union comp,←sum_union xk,sum_add_sum_compl,hw.2]
  have small := order
  unfold value at small
  rw [sum_union fg,sum_union ab] at small
  change value w F+value w G≤value w A+value w B at small
  have slack := (trace_slack sy tf hw.1 X uv (vA u ua) (vB v vb)).2.2
  change |value w C-value w D|≤δ-(value w X-value w C-value w D) at slack
  have scale := mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr band)
  have mult := congrArg (fun t : ℝ=>t*(value w X+5*δ)) all
  have ms S : weight (s S)=value w S := by simp [weight,s,shore,value]
  simp only [ms] at cross
  dsimp only at cross ⊢
  rw [abs_sub_comm (value w B) (value w A)] at cross
  change beta _ _≤(1-value w X-z)*(value w X+5*δ)/16+_*(z+_+δ)/4
  change form _ (s A) (s D)≤_ at first
  change form _ (s B) (s C)≤_ at second
  dsimp only at mult
  nlinarith only [cross,first,second,f,g,slack,all,scale,mult]

theorem joint_budget {b x z δ h : ℝ}
    (physical : b≤(1-x-z)*(x+5*δ)/16+(919/2500)*(z+h+δ)/4)
    (budget : (1-x-z)*(x+5*δ)/16+(919/2500)*(z+h+δ)/4≤2443/100000) :
    b≤2443/100000 ∧ b<489/20000 := ⟨physical.trans budget,lt_of_le_of_lt (physical.trans budget) (by norm_num)⟩
end
end SparseHalfSuite.TraceCut
#print axioms SparseHalfSuite.TraceCut.two_core
#print axioms SparseHalfSuite.TraceCut.joint_budget

