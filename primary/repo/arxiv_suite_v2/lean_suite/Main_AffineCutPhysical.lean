import Main_AffineCutPrice
import Main_SmallCutPhysical
import Main_DiscreteCompletion
open Finset R3Spectral
namespace SparseHalfSuite.Cuts.AffineResidual
open Minimum PathStructure DegreeReduction Deletion
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem strict_cut (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E)
    (ir : Irreflexive E) (tf : TriangleFree E) {w : V I} (hw : capacities w) (S : Finset I)
    (smaller : value w S≤1/2) {t : ℝ} (t0 : 0≤t) (t1 : t<1) (cap : insideCost (matrixOf E) w S≤K t) :
    beta (matrixOf E) w<price t := by
  by_contra! bad
  let A:=matrixOf E
  let X:=shore w S
  let Y:=shore w Sᶜ
  let x:=value w S
  let y:=1-x
  let j:=energy A Y
  let u:=energy A X
  have tr:=matrix_triangle E sy ir tf
  have nn i j : 0≤A i j := by rcases tr.entries i j with v|v <;> simp [A,v]
  have x0:=shore_nonneg hw S
  have y0:=shore_nonneg hw Sᶜ
  have u0 : 0≤u := div_nonneg (nonnegative_form A nn X X x0 x0) (by norm_num)
  have cut : u+j≤K t := cap
  have mx : (∑ i,X i)=x := by simp [X,x,value,shore]
  have my : (∑ i,Y i)=y := by
    have eq:=congrArg (fun f : V I=>∑ i,f i) (shore_decomposition w S)
    change (∑ i,(X i+Y i))=∑ i,w i at eq;rw [sum_add_distrib,hw.2,mx] at eq
    dsimp [y];linarith
  change x≤1/2 at smaller
  change price t≤beta A w at bad
  have upper : x<1/2 := by
    by_contra! no
    have bound:=cut_lottery A tr.symmetry hw S mx smaller
    rw [le_antisymm smaller no] at bound;norm_num at bound
    have gap : K t/2<price t := by unfold price K;linarith
    change insideCost A w S≤K t at cap;linarith
  have big : 1/2<y := by dsimp [y];linarith
  have yp : 0<y := by linarith
  have price0 : 0<price t := by unfold price K;linarith
  have lower : 1/3≤x := by
    by_contra! short
    have prop:=proportional_shore A tr.symmetry hw Sᶜ my big.le bad
    change 4*price t*y^2≤j at prop
    have aa:=mul_nonneg (show 0≤y-2/3 by dsimp [y];linarith) (show 0≤y+2/3 by linarith)
    have bb:=mul_nonneg aa price0.le
    have gap : K t<(16/9)*price t := by unfold price K;linarith
    nlinarith only [prop,cut,u0,gap,bb]
  have restore:=shore_envelope sy ir tf hw Completion.discrete_completion_proved S (x:=x) rfl lower smaller
  change beta A w≤u+cutEnvelope x at restore
  have jcap:=density (x:=x) (j:=j) t0 t1.le (by linarith) (by linarith)
  let ν i:=Y i/y
  have law : capacities ν := ⟨fun i=>div_nonneg (y0 i) yp.le,by
    simp only [ν,div_eq_mul_inv,←sum_mul,my,mul_inv_cancel₀ yp.ne']⟩
  have split : (fun i=>X i+y*ν i)=w := by
    rw [←shore_decomposition w S];funext i
    change X i+y*(Y i/y)=X i+Y i;field_simp
  have normalized : y^2*energy A ν=j := by
    have orig : (fun i=>y*ν i)=Y := by funext i;dsimp [ν];field_simp
    have bill:=R4Rounding.costScale A ν y
    change energy A (fun i=>y*ν i)=y^2*energy A ν at bill
    rw [orig] at bill;exact bill.symm
  have budget : energy A ν≤M t := by
    apply (le_of_mul_le_mul_left _ (sq_pos_of_pos yp))
    rw [normalized,mul_comm];exact jcap
  have pure:=shore_price A tr X ν x0 law t0 t1.le big (by rw [mx];dsimp [y];ring) (by rw [split];exact bad) budget
  have main:=mul_le_mul_of_nonneg_right pure yp.le
  rw [show 1-y=x by dsimp [y];ring,show y*x*energy A ν*y=x*(y^2*energy A ν) by ring,normalized] at main
  have finish:=mul_le_mul_of_nonneg_left (show price t+j≤K t+cutEnvelope x by linarith) (show 0≤x by linarith)
  have against:=(scalar_price t0 t1.le lower).2 t1
  dsimp [y] at main
  nlinarith only [main,finish,against]

theorem affine_cut (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    {w : V I} (hw : capacities w) (S : Finset I) (smaller : value w S≤1/2) {k : ℝ}
    (lo : 3831/100000≤k) (hi : k≤1/25) (cap : insideCost (matrixOf E) w S≤k) :
    beta (matrixOf E) w≤9/1000+(3/8)*k ∧ (k<1/25 → beta (matrixOf E) w<9/1000+(3/8)*k) := by
  rcases lt_or_eq_of_le hi with strict|rfl
  · let t:=(k-3831/100000)*(100000/169)
    have t0 : 0≤t := by dsimp [t];linarith
    have t1 : t<1 := by dsimp [t];linarith
    have eq : K t=k := by unfold K t;ring
    have bound:=strict_cut E sy ir tf hw S smaller t0 t1 (eq.symm ▸ cap)
    rw [price,eq] at bound
    exact ⟨bound.le,fun _=>bound⟩
  · exact ⟨(one_twenty_fifth_cut E sy ir tf Completion.discrete_completion_proved hw S smaller cap).trans (by norm_num),fun h=>False.elim ((lt_irrefl _) h)⟩
end
end SparseHalfSuite.Cuts.AffineResidual
#print axioms SparseHalfSuite.Cuts.AffineResidual.strict_cut
#print axioms SparseHalfSuite.Cuts.AffineResidual.affine_cut

