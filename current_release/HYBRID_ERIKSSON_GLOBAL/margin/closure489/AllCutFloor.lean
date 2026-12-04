import CheapMomentStability
import Main_SmallCutPhysical
import Main_DiscreteCompletion
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction Deletion
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem uniform_cut_floor (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E)
    (ir : Irreflexive E) (tf : TriangleFree E) {w : V I} (hw : capacities w) {B C M:ℝ}
    (bp : 0<B) (small : C<(16/9)*B) (balanced:C<2*B)
    (density : ∀ x j:ℝ,1/3≤x → x<1/2 → j≤C → j≤C+cutEnvelope x-B → j≤M*(1-x)^2)
    (guard : ∀ μ:ℝ,μ≤M → μ-4*B+(4*B+μ)^2/(1+4*B)<(2*μ)^2)
    (price : ∀ x:ℝ,1/3≤x → x<1/2 → x*(C+cutEnvelope x)<B)
    (bad : B≤beta (matrixOf E) w) (Z:Finset I) : C < insideCost (matrixOf E) w Z := by
  let A:=matrixOf E
  have oriented (S:Finset I) (smaller:value w S≤1/2) (cap:insideCost A w S≤C) : False := by
    let X:=shore w S
    let Y:=shore w Sᶜ
    let x:=value w S
    let y:=1-x
    let u:=energy A X
    let j:=energy A Y
    have tr:=matrix_triangle E sy ir tf
    have nn v z:0≤A v z := by rcases tr.entries v z with h|h <;> simp [A,h]
    have x0:=shore_nonneg hw S
    have y0:=shore_nonneg hw Sᶜ
    have u0:0≤u := div_nonneg (nonnegative_form A nn X X x0 x0) (by norm_num)
    have cut : u+j≤C := cap
    have mx:(∑ v,X v)=x := by simp [X,x,value,shore]
    have my:(∑ v,Y v)=y := by
      have eq:=congrArg (fun f:V I=>∑ v,f v) (shore_decomposition w S)
      change (∑ v,(X v+Y v))=∑ v,w v at eq
      rw [sum_add_distrib,hw.2,mx] at eq
      dsimp [y];linarith
    change x≤1/2 at smaller
    change B≤beta A w at bad
    have upper:x<1/2 := by
      by_contra! no
      have bound:=cut_lottery A tr.symmetry hw S mx smaller
      rw [le_antisymm smaller no] at bound
      norm_num at bound
      linarith only [bad,bound,cap,balanced]
    have big:1/2<y := by dsimp [y];linarith
    have yp:0<y := by linarith
    have prop:=proportional_shore A tr.symmetry hw Sᶜ my big.le bad
    change 4*B*y^2≤j at prop
    have lower:1/3≤x := by
      by_contra! short
      have m:0≤y-2/3 := by dsimp [y];linarith
      have yy: (4/9:ℝ)≤y^2 := by nlinarith only [mul_nonneg m (by linarith : 0≤y+2/3)]
      nlinarith only [prop,cut,u0,small,mul_le_mul_of_nonneg_left yy bp.le]
    have xp:0<x := by linarith
    have restore:=shore_envelope sy ir tf hw Completion.discrete_completion_proved S (x:=x) rfl lower smaller
    change beta A w≤u+cutEnvelope x at restore
    have jcap:=density x j lower upper (by linarith only [cut,u0]) (by linarith only [cut,restore,bad])
    let ν v:=Y v/y
    have law:capacities ν := ⟨fun v=>div_nonneg (y0 v) yp.le,by simp only [ν,div_eq_mul_inv,←sum_mul,my,mul_inv_cancel₀ yp.ne']⟩
    have split:(fun v=>X v+y*ν v)=w := by
      rw [←shore_decomposition w S];funext v
      change X v+y*(Y v/y)=X v+Y v
      field_simp
    let μ:=energy A ν
    have normalized:y^2*μ=j := by
      have bill:=R4Rounding.costScale A ν y
      change energy A (fun v=>y*ν v)=y^2*μ at bill
      rw [show (fun v=>y*ν v)=Y from funext (fun v=>by dsimp [ν];field_simp)] at bill
      exact bill.symm
    have budget:μ≤M := by
      apply le_of_mul_le_mul_left (a:=y^2) _ (sq_pos_of_pos yp)
      rw [normalized,mul_comm];exact jcap
    have mass:(∑ v,X v)=1-y := by rw [mx];dsimp [y];ring
    have pure:=pure_moment_guard A tr X ν x0 law big bp.le mass (show B≤beta A (fun v=>X v+y*ν v) by rw [split];exact bad) (guard μ budget)
    let q:=1-1/(2*y)
    have q0:0<q := by dsimp [q];have := (div_lt_one (show 0<2*y by linarith)).mpr (show 1<2*y by linarith);linarith
    change 0≤(μ*(1-2*q)-B/y^2)/q at pure
    have sign:=(le_div_iff₀ q0).mp pure
    rw [zero_mul] at sign
    have scaled:=mul_nonneg sign (sq_nonneg y)
    have id:(μ*(1-2*q)-B/y^2)*y^2=y*(1-y)*μ-B := by dsimp [q];field_simp [yp.ne'];ring
    rw [id] at scaled
    have high:=mul_le_mul_of_nonneg_right (sub_nonneg.mp scaled) yp.le
    rw [show 1-y=x by dsimp [y];ring,show y*x*μ*y=x*(y^2*μ) by ring,normalized] at high
    have keep:B+j≤C+cutEnvelope x := by linarith only [bad,restore,cut]
    have pr:=price x lower upper
    dsimp [y] at high
    nlinarith only [pr,high,mul_le_mul_of_nonneg_left keep xp.le]
  by_contra! h
  by_cases side:value w Z≤1/2
  · exact oriented Z side h
  · have total:value w Z+value w Zᶜ=1 := (sum_add_sum_compl Z w).trans hw.2
    exact oriented Zᶜ (by linarith) (by simpa only [insideCost,compl_compl,add_comm] using h)
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.uniform_cut_floor
