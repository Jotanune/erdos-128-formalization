import Main_RegionalDistance
import Main_RegionalSections
open Finset R3Spectral
namespace SparseHalfSuite.TraceCut
open Cuts Minimum PathStructure DegreeReduction FiniteRows
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E] {w : V I}

/- Across an edge the two large traces are necessarily close to complementary. -/
omit [Fintype I] in theorem trace_slack (sy : Symmetric E) (tf : TriangleFree E) (nn : ∀ i,0≤w i)
    (X : Finset I) {u v : I} (uv : E u v) {δ : ℝ}
    (hu : (value w X-δ)/2≤value w (traceRow E X u)) (hv : (value w X-δ)/2≤value w (traceRow E X v)) :
    let a := value w (traceRow E X u)
    let b := value w (traceRow E X v)
    let e := value w X-a-b
    0≤e ∧ e≤δ ∧ |a-b|≤δ-e := by
  have dis := traces_disjoint sy tf X uv
  have upper := mass_mono nn (union_subset (filter_subset (E u) X) (filter_subset (E v) X))
  change value w (traceRow E X u∪traceRow E X v)≤value w X at upper
  rw [show value w (traceRow E X u∪traceRow E X v)=_ from sum_union (f:=w) dis] at upper
  change value w (traceRow E X u)+value w (traceRow E X v)≤value w X at upper
  dsimp only
  exact ⟨by linarith,by linarith,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem overlap_bill (sy : Symmetric E) (tf : TriangleFree E) (nn : ∀ i,0≤w i)
    {A B X : Finset I} {δ : ℝ} (large : ∀ i∈A,value w B/2<value w (traceRow E B i))
    (lowA : ∀ i∈A,(value w X-δ)/2≤value w (traceRow E X i))
    (lowB : ∀ i∈B,(value w X-δ)/2≤value w (traceRow E X i))
    {u v : I} (ua : u∈A) (uv : E u v) :
    form (matrixOf E) (shore w A) (shore w (traceRow E X v))≤δ*value w A := by
  let C := traceRow E X u
  let D := traceRow E X v
  have cd := traces_disjoint sy tf X uv
  have bound (i : I) (hi : i∈A) : value w (traceRow E D i)≤δ := by
    obtain ⟨j,jB,uj,ij⟩ := incident_of_common.mpr (two_overlap nn (filter_subset _ _) (filter_subset _ _)
      (large u ua) (large i hi))
    have step := trace_step sy tf nn X uj (sy ij)
    have sub := mass_mono nn (trace_outside (E:=E) X C D (filter_subset _ _) cd i)
    change value w (traceRow E X i\C)≤_ at step
    linarith only [sub,step,lowA u ua,lowB j jB]
  rw [cross_on_sets]
  have sum := sum_le_sum (s:=A) fun i hi=>mul_le_mul_of_nonneg_left (bound i hi) (nn i)
  rwa [←sum_mul,mul_comm (∑ i∈A,w i) δ] at sum

theorem total_incidence (sy : Symmetric E) (tf : TriangleFree E) (nn : ∀ i,0≤w i)
    {X C D F G : Finset I} (cx : C⊆X) (dx : D⊆X) (cd : Disjoint C D) {δ : ℝ}
    (large : ∀ i∈F,value w G/2<value w (traceRow E G i))
    (low : ∀ j∈G,(value w X-δ)/2≤value w (traceRow E X j)) :
    form (matrixOf E) (shore w F) (shore w C)+form (matrixOf E) (shore w F) (shore w D)
      ≤ (value w X+δ)/2*value w F := by
  have g0 : 0≤value w G := sum_nonneg fun i _=>nn i
  have bound (i : I) (hi : i∈F) : value w (traceRow E C i)+value w (traceRow E D i)≤(value w X+δ)/2 := by
    have ne : (traceRow E G i).Nonempty := by
      by_contra! h
      have z : value w (traceRow E G i)=0 := by rw [not_nonempty_iff_eq_empty.mp h];simp [value]
      linarith only [z,large i hi,g0]
    obtain ⟨j,hj⟩ := ne
    obtain ⟨jg,ij⟩ := mem_filter.mp hj
    have sep := traces_disjoint sy tf X ij
    have total := mass_mono nn (union_subset (filter_subset (E i) X) (filter_subset (E j) X))
    change value w (traceRow E X i∪traceRow E X j)≤value w X at total
    rw [show value w (traceRow E X i∪traceRow E X j)=_ from sum_union (f:=w) sep] at total
    have sep' := cd.mono (filter_subset (E i) C) (filter_subset (E i) D)
    have smaller := mass_mono nn (union_subset (trace_intersection (E:=E) X C cx i) (trace_intersection (E:=E) X D dx i))
    rw [show value w (traceRow E C i∪traceRow E D i)=_ from sum_union (f:=w) sep'] at smaller
    change value w (traceRow E X i)+value w (traceRow E X j)≤value w X at total
    change value w (traceRow E C i)+value w (traceRow E D i)≤value w (traceRow E X i) at smaller
    linarith only [total,smaller,low j jg]
  simp only [cross_on_sets,←sum_add_distrib,←mul_add]
  have sum := sum_le_sum (s:=F) fun i hi=>mul_le_mul_of_nonneg_left (bound i hi) (nn i)
  rwa [←sum_mul,mul_comm (∑ i∈F,w i) _] at sum

theorem no_bill (w : V I) {A B : Finset I} (none : ∀ i∈A,∀ j∈B,¬E i j) :
    form (matrixOf E) (shore w A) (shore w B)=0 := by
  rw [cross_on_sets]
  apply sum_eq_zero;intro i hi
  have em : traceRow E B i=∅ := eq_empty_iff_forall_notMem.mpr
    fun j hj=>none i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2
  simp [em,value]
end
end SparseHalfSuite.TraceCut
#print axioms SparseHalfSuite.TraceCut.trace_slack
#print axioms SparseHalfSuite.TraceCut.overlap_bill
#print axioms SparseHalfSuite.TraceCut.total_incidence
#print axioms SparseHalfSuite.TraceCut.no_bill

