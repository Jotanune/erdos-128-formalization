import Main_CrossObstruction
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction Deletion
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem cross_guard (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (ext : DiscreteCompletion) {w : V I} (hw : capacities w) (S : Finset I)
    (small : (∑ i,shore w S i)≤1/2) (bad : 1/50<beta (matrixOf E) w) :
    let A := matrixOf E
    let i := insideCost A w S
    let P := energy A w
    P-i<min (1/6) (5*P/6) := by
  classical
  let A := matrixOf E
  let X := shore w S
  let Y := shore w Sᶜ
  let x := ∑ i,X i
  let y := 1-x
  let u := energy A X
  let j := energy A Y
  let i := insideCost A w S
  let P := energy A w
  let C := form A Y X
  let b := beta A w
  have tr := matrix_triangle E sy ir tf
  have sx : (∑ t,X t)=x := rfl
  have iSplit : u+j=i := rfl
  have wsplit := shore_decomposition w S
  have eq := R4Rounding.splitCost A tr.symmetry X Y 1 1
  simp only [one_mul,mul_one,one_pow] at eq
  have cut : P=i+C := by
    change energy A (fun t=>X t+Y t)=u+j+form A X Y at eq
    rw [show (fun t=>X t+Y t)=w from wsplit,form_symm tr.symmetry] at eq;exact eq
  have density : P≤1/5 := degree_density E sy ir tf ext hw bad.le
  have floor : 3/100 < i := by by_contra! h;exact (not_le_of_gt bad) (cheap_cut E sy ir tf ext hw S h)
  change P-i<min (1/6) (5*P/6)
  by_contra! highCut
  have high : 5*i≤C := by
    by_cases h : 1/6≤5*P/6
    · rw [min_eq_left h] at highCut;linarith
    · rw [min_eq_right (le_of_not_ge h)] at highCut;linarith
  have budget : i≤1/30 := by linarith
  haveI : Nonempty I := by
    by_contra! no
    haveI : IsEmpty I := ⟨fun j=>no ⟨j⟩⟩
    have z := hw.2;simp at z
  obtain ⟨v,_,major⟩ := exists_max_image (univ : Finset I) (row A Y) univ_nonempty
  let a := row A Y v
  have aCap : a≤2/5 := trace_bound E sy ir tf ext hw Sᶜ bad.le v
  have xp0 : 0≤x := sum_nonneg fun t _=>shore_nonneg hw S t
  have mx := sum_le_sum (s:=univ) (fun t _=>mul_le_mul_of_nonneg_left (major t (mem_univ _)) (shore_nonneg hw S t))
  rw [←sum_mul] at mx;change form A X Y≤x*a at mx;rw [form_symm tr.symmetry] at mx
  change C≤x*a at mx
  have up := mul_le_mul_of_nonneg_left aCap xp0
  have lower : 3/8<x := by linarith only [up,mx,floor,high]
  have hi : x<1/2 := by
    by_contra! h
    have eq : x=1/2 := le_antisymm small h
    have coin := cut_lottery A tr.symmetry hw S sx small
    change b≤(i+2*(1/2-x)*(i+C))/_ at coin
    rw [eq] at coin;norm_num at coin;linarith only [budget,coin,bad]
  have room : 1/2-x≤a := by
    by_contra! h
    have xa := mul_lt_mul_of_pos_left h (show 0<x by linarith)
    nlinarith only [xa,mx,high,floor,sq_nonneg (x-1/4)]
  have my : (∑ t,Y t)=y := by
    have eq := congrArg (fun f : V I=>∑ t,f t) wsplit
    change (∑ t,(X t+Y t))=∑ t,w t at eq
    rw [sum_add_distrib,hw.2,sx] at eq;dsimp [y];linarith
  have buys := raw_conversion A tr hw X Y (shore_nonneg hw S) (shore_nonneg hw Sᶜ)
    (fun t=>(congrFun wsplit t).symm) v my (h:=1/2-x) (by dsimp [y];ring) (by linarith)
    (a:=a) rfl (by linarith) room
  have xm : value w S=x := by simp [value,x,X,shore]
  have complete := medium_shore E sy ir tf ext hw S (xm ▸ lower) (xm ▸ hi.le)
  rw [xm] at complete
  exact physical_cross (by linarith) hi aCap budget floor high mx iSplit bad complete buys.2.2

theorem structural_cut (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (ext : DiscreteCompletion) {w : V I} (hw : capacities w) (S : Finset I)
    (bad : 1/50<beta (matrixOf E) w) :
    let P := energy (matrixOf E) w
    let i := insideCost (matrixOf E) w S
    max (3/100) (P/6) < i ∧ P-i<min (1/6) (5*P/6) := by
  let P := energy (matrixOf E) w
  let i := insideCost (matrixOf E) w S
  have floor : 3/100 < i := by by_contra! h;exact (not_le_of_gt bad) (cheap_cut E sy ir tf ext hw S h)
  have pay : P-i<min (1/6) (5*P/6) := by
    by_cases small : (∑ t,shore w S t)≤1/2
    · exact cross_guard E sy ir tf ext hw S small bad
    · have eq := congrArg (fun f : V I=>∑ t,f t) (shore_decomposition w S)
      change (∑ t,(shore w S t+shore w Sᶜ t))=∑ t,w t at eq
      rw [sum_add_distrib,hw.2] at eq
      have h := cross_guard E sy ir tf ext hw Sᶜ (by linarith) bad
      simpa only [compl_compl,insideCost,add_comm (energy _ (shore w Sᶜ)),i,P] using h
  exact ⟨max_lt floor (by linarith only [(lt_min_iff.mp pay).2]),pay⟩
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.cross_guard
#print axioms SparseHalfSuite.Cuts.structural_cut
