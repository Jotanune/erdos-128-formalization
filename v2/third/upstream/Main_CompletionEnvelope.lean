import Main_CompletionMean
open Finset R3Spectral
namespace SparseHalfSuite.Completion
open Cuts Minimum PathStructure DegreeReduction FiniteRows TraceCut
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E] {w : V I}

def lowerEnvelope (a : ℝ) := 3*a^2/2-5*a/4+9/32

theorem stopped_completion (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) (hw : capacities w)
    (A : Finset I) (ind : Independent E A) (maximal : ∀ S,Independent E S→value w S≤value w A)
    (bottom : 1/3≤value w A) (small : value w A<1/2) {ceiling : ℝ}
    (sup : value w A*(1/2-value w A)/2≤ceiling)
    (abundant : ∀ b : ℝ,value w A≤b → b<1/2 →
      (1/2-value w A)*(b-value w A)+b*(1/2-b)/2≤ceiling) : beta (matrixOf E) w≤ceiling := by
  let a := value w A
  let k := 1/2-a
  let M := matrixOf E
  have tr := Deletion.matrix_triangle E sy ir tf
  have k0 : 0<k := sub_pos.mpr small
  change a*k/2≤ceiling at sup
  rcases greedy_stop sy ir tf hw A ind small with early|⟨B,ab,short,bill,stop⟩
  · have cmp : k^2≤a*k/2 := by
      change 1/3≤a at bottom
      have := mul_nonneg k0.le (show 0≤a/2-k by dsimp [k];linarith);nlinarith only [this]
    exact early.trans (cmp.trans sup)
  let b := value w B
  let h := 1/2-b
  let d := 1-a-b
  let U := shore w B
  have m : (∑ i,U i)=b := by simp [U,b,shore,value]
  have u0 := shore_nonneg hw B
  have ha : a≤b := mass_mono hw.1 ab
  change b<1/2 at short
  change energy M U≤k*(b-a) at bill
  have h0 : 0<h := sub_pos.mpr short
  have quota : b+h=1/2 := by dsimp [h];ring
  have enough : h<d := by dsimp [h,d];linarith
  obtain ⟨D,cap,mass,prices⟩ := exterior_pool sy ir tf hw A B maximal small short stop
  have d0 i := (cap i).1
  have space i := (cap i).2
  have price i (pos : 0<D i) : row M U i≤b/2 := (prices i pos).2
  by_cases large : ∃ v,0<U v ∧ h≤row M D v
  · obtain ⟨v,_,hit⟩ := large
    have pay := abundant_draw tr hw U D v u0 d0 space h0 m quota price hit
    have cap := abundant b ha short
    change k*(b-a)+b*h/2≤ceiling at cap
    nlinarith only [pay,bill,cap]
  · push_neg at large
    have draw (i : I) (pos : 0<U i) := scarce_draw tr hw U D i u0 d0 space m mass quota enough (large i pos) price
    have slope : 0≤k+h/2-3*d/4 := by dsimp [k,h,d];linarith only [ha]
    have avg := mean_draw tr.symmetry U D u0 d0 (b:=b) (d:=d) (h:=h) (k:=k)
      (by change 1/3≤a at bottom;linarith only [ha,bottom]) m mass slope
      (c:=beta M w) (bill:=energy M U) (fun i pos=>⟨(prices i pos).1.le,price i pos⟩)
      (fun i pos=>by simpa only [drawCost,add_assoc] using draw i pos)
    have sign := mul_nonneg (show 0≤3*a-1 by change 1/3≤a at bottom;linarith) (sub_nonneg.mpr ha)
    apply le_trans _ sup
    dsimp only [drawCost,d,h,k] at *
    nlinarith only [avg,bill,sign,sq_nonneg (b-a)]

theorem lower_completion (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) (hw : capacities w)
    (A : Finset I) (ind : Independent E A) (maximal : ∀ S,Independent E S→value w S≤value w A)
    (bottom : 1/3≤value w A) (top : value w A≤3/8) : beta (matrixOf E) w≤lowerEnvelope (value w A) := by
  apply stopped_completion sy ir tf hw A ind maximal bottom (by linarith)
  · unfold lowerEnvelope;nlinarith only [sq_nonneg (value w A-3/8)]
  · intro b _ _;unfold lowerEnvelope;nlinarith only [sq_nonneg (b-3/4+value w A)]

theorem upper_completion_greedy (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    (hw : capacities w) (A : Finset I) (ind : Independent E A)
    (maximal : ∀ S,Independent E S→value w S≤value w A) (bottom : 3/8≤value w A) (top : value w A≤1/2) :
    beta (matrixOf E) w≤value w A*(1/2-value w A)/2 := by
  rcases top.lt_or_eq with small|eq
  · apply stopped_completion sy ir tf hw A ind maximal (by linarith) small le_rfl
    intro b low _
    have compare := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr low)
      (show 3/4-3/2*value w A-b/2≤0 by linarith)
    nlinarith only [compare]
  · have zero := large_independent hw A ind eq.ge
    simpa [eq] using zero

theorem high_degree (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E) (hw : capacities w)
    (published : DiscreteCompletion) {v : I} (high : 919/2500≤row (matrixOf E) w v) :
    beta (matrixOf E) w≤152779/6250000 := by
  classical
  let S := traceRow E univ v
  have val : row (matrixOf E) w v=value w S := by
    have all : shore w univ=w := by funext i;simp [shore]
    simpa only [all,S] using row_on_set (E:=E) w univ v
  let family := (univ : Finset (Finset I)).filter (Independent E)
  have mem : S∈family := mem_filter.mpr ⟨mem_univ _,trace_independent sy tf _ _⟩
  obtain ⟨A,hA,maximal⟩ := exists_max_image family (value w) ⟨S,mem⟩
  have ind := (mem_filter.mp hA).2
  let a := value w A
  have low : 919/2500≤a := high.trans (val ▸ maximal S mem)
  by_cases big : 1/2≤a
  · exact (large_independent hw A ind big).trans (by norm_num)
  by_cases upper : 3/8<a
  · have bill := completion_interior published E sy ir tf hw A ind upper (le_of_not_ge big)
    change _≤a*(1/2-a)/2 at bill
    have factor := mul_nonneg (sub_nonneg.mpr upper.le) (show 0≤a-1/8 by linarith)
    nlinarith only [bill,factor]
  · have paid := lower_completion sy ir tf hw A ind (fun t it=>maximal t (mem_filter.mpr ⟨mem_univ _,it⟩))
      (show 1/3≤a by linarith) (le_of_not_gt upper)
    have factor := mul_nonneg (sub_nonneg.mpr low) (show 0≤5/4-3/2*(a+919/2500) by linarith)
    change _≤lowerEnvelope a at paid
    unfold lowerEnvelope at paid;nlinarith only [paid,factor]
end
end SparseHalfSuite.Completion
#print axioms SparseHalfSuite.Completion.lower_completion
#print axioms SparseHalfSuite.Completion.high_degree


#print axioms SparseHalfSuite.Completion.stopped_completion
#print axioms SparseHalfSuite.Completion.upper_completion_greedy
