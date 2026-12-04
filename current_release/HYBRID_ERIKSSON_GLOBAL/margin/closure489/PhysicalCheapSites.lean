import RootPurchase
import RootGeometry
import CheapPhysicalMoment
import Main_SmallCutPhysical
import Main_DiscreteCompletion
open Finset R3Spectral CheapCutTwoRoots
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction Deletion
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem physical_cheap_sites (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E)
    (ir : Irreflexive E) (tf : TriangleFree E) {w : V I}
    (hw : capacities w) (S : Finset I) (smaller : value w S≤1/2)
    (cap : insideCost (matrixOf E) w S≤1/25) (bad : T≤beta (matrixOf E) w) :
    let A:=matrixOf E
    let x:=value w S
    ∃ (p q:Law I) (r:ℝ),
      (∀ v,shore w S v=x*p.w v) ∧ (∀ v,shore w Sᶜ v=(1-x)*q.w v) ∧
      xl≤x ∧ x≤xh ∧ rl≤r ∧ r≤rh ∧ E2 q A=r ∧
      q.E (fun z=>|degrees q A z-r|)≤epsCap ∧ lCap≤q.E (coverage p A) ∧
      minCut ≤ insideCost A w S := by
  intro A x
  let X:=shore w S
  let Y:=shore w Sᶜ
  let y:=1-x
  let j:=energy A Y
  let u:=energy A X
  let i:=insideCost A w S
  have tr:=matrix_triangle E sy ir tf
  have nn v z : 0≤A v z := by rcases tr.entries v z with h|h <;> simp [A,h]
  have aa v z : A v z≤1 := by rcases tr.entries v z with h|h <;> simp [A,h]
  have x0:=shore_nonneg hw S
  have y0:=shore_nonneg hw Sᶜ
  have u0:0≤u := div_nonneg (nonnegative_form A nn X X x0 x0) (by norm_num)
  have cut : u+j≤1/25 := cap
  have mx:(∑ v,X v)=x := by simp [X,x,value,shore]
  have my:(∑ v,Y v)=y := by
    have eq:=congrArg (fun f:V I=>∑ v,f v) (shore_decomposition w S)
    change (∑ v,(X v+Y v))=∑ v,w v at eq
    rw [sum_add_distrib,hw.2,mx] at eq
    dsimp [y];linarith
  change x≤1/2 at smaller
  change T≤beta A w at bad
  have upper:x<1/2 := by
    by_contra! no
    have bound:=cut_lottery A tr.symmetry hw S mx smaller
    rw [le_antisymm smaller no] at bound
    norm_num at bound
    change insideCost A w S≤1/25 at cap
    dsimp [T] at bad
    linarith
  have big:1/2<y := by dsimp [y];linarith
  have yp:0<y := by linarith
  have prop:=proportional_shore A tr.symmetry hw Sᶜ my big.le bad
  change 4*T*y^2≤j at prop
  have lower:1/3≤x := by
    by_contra! short
    have m:0≤y-2/3 := by dsimp [y];linarith
    dsimp [T] at prop
    nlinarith only [prop,cut,u0,mul_nonneg m (by linarith : 0≤y+2/3)]
  have xp:0<x := by linarith
  have restore:=shore_envelope sy ir tf hw Completion.discrete_completion_proved S (x:=x) rfl lower smaller
  change beta A w≤u+cutEnvelope x at restore
  have jcap:=small_cut_density (x:=x) (j:=j) (by linarith only [cut,u0]) (by dsimp [T] at bad;linarith only [bad,restore,cut])
  let p:Law I:=⟨fun v=>X v/x,fun v=>div_nonneg (x0 v) xp.le,by simp only [div_eq_mul_inv,←sum_mul,mx,mul_inv_cancel₀ xp.ne']⟩
  let q:Law I:=⟨fun v=>Y v/y,fun v=>div_nonneg (y0 v) yp.le,by simp only [div_eq_mul_inv,←sum_mul,my,mul_inv_cancel₀ yp.ne']⟩
  have xw v:X v=x*p.w v := by dsimp [p];field_simp
  have yw v:Y v=y*q.w v := by dsimp [q];field_simp
  have law:capacities q.w := ⟨q.nn,q.mass⟩
  have split:(fun v=>X v+y*q.w v)=w := by rw [←shore_decomposition w S];funext v;change _=X v+Y v;rw [yw]
  let μ:=energy A q.w
  have normalized:y^2*μ=j := by
    have bill:=R4Rounding.costScale A q.w y
    change energy A (fun v=>y*q.w v)=y^2*μ at bill
    rw [show (fun v=>y*q.w v)=Y from funext (fun v=>(yw v).symm)] at bill
    exact bill.symm
  have budget:μ≤203/2000 := by
    apply le_of_mul_le_mul_left (a:=y^2) _ (sq_pos_of_pos yp)
    rw [normalized,mul_comm];exact jcap
  have eqm:(∑ v,X v)=1-y := by rw [mx];dsimp [y];ring
  have viol:T≤beta A (fun v=>X v+y*q.w v) := split ▸ bad
  have law0:=near_cheap_site_law A tr X q.w x0 law big eqm viol budget
  let t:=1-1/(2*y)
  let σ:=(μ-4*T*(1/(2*y))^2)/t-2*μ
  change 0≤σ ∧ (∑ v,q.w v*(if row A q.w v≤t then 119/1000000 else (row A q.w v-2*μ)^2))≤(2*μ)*σ at law0
  have tpay:t*y=1/2-x := by dsimp [t,y];field_simp;ring
  have tp:0<t := by apply pos_of_mul_pos_left (b:=y) _ yp.le;rw [tpay];linarith
  have algebra:σ*(y^2*(1/2-x))=x*j-T*y := by
    rw [←normalized,←tpay];dsimp only [σ];field_simp [tp.ne',yp.ne']
    dsimp [t,y];field_simp;ring
  have keep : j + T ≤ i + cutEnvelope x := by change j + T ≤ (u+j)+_;linarith only [bad,restore]
  have geo:=geometry lower upper cap keep prop normalized algebra law0.1 tpay
  obtain ⟨xmin,xmax,rmin,rmax,qr,sg,imin,anch⟩:=geo
  have rd v:degrees q A v=row A q.w v := by
    apply sum_congr rfl;intro z _;ring
  have den:E2 q A=2*μ := by
    change (∑ v,q.w v*degrees q A v)=2*μ
    simp only [rd,μ,energy,R4Rounding.cost,form];ring
  have d0 v:0≤degrees q A v := q.nonneg (nn v)
  have moment:q.E (fun v=>if degrees q A v≤t then 119/1000000 else (degrees q A v-2*μ)^2)≤(2*μ)*σ := by
    simpa only [Law.E,CheapCutTwoRoots.avg,rd] using law0.2
  obtain ⟨pl,dev⟩:=concentration q (degrees q A) d0 qr ((by norm_num [rl]:0≤rl).trans rmin) rmax sg moment
  refine ⟨p,q,2*μ,xw,yw,xmin,xmax,rmin,rmax,den,dev,?_,imin⟩
  apply anchored_integral p q A tr.symmetry nn aa xmin xmax rmin den tpay anch pl dev
  intro v hi
  have rate := ((physical_site A tr X q.w x0 law big eqm viol v).2 (show t≤row A q.w v by rw [←rd];exact hi.le)).2
  change (T-u)/y^2*row A q.w v≤t*(form A (neighborMass A q.w v) X/y) at rate
  have line (z:I) : row A X z=x*coverage p A z := by
    change (∑ b,A z b*X b)=x*(∑ b,p.w b*A b z)
    rw [mul_sum];apply sum_congr rfl;intro b _
    rw [xw,show A z b=A b z from tr.symmetry z b];ring
  have exterior : form A (neighborMass A q.w v) X=x*q.E (fun z=>A v z*coverage p A z) := by
    change (∑ z,(A v z*q.w z)*row A X z)=x*(∑ z,q.w z*(A v z*coverage p A z))
    rw [mul_sum];apply sum_congr rfl;intro z _;rw [line];ring
  rw [exterior] at rate
  have mult:=mul_le_mul_of_nonneg_right rate (sq_nonneg y)
  have calc1 (b:ℝ):(T-u)/y^2*b*y^2=(T-u)*b := by field_simp;ring
  have calc2 (b:ℝ):t*(x*b/y)*y^2=x*(t*y)*b := by field_simp;ring
  rw [calc1,calc2,tpay,←rd] at mult
  change (T-((u+j)-j))*degrees q A v≤_
  simpa only [add_sub_cancel_right] using mult
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.physical_cheap_sites




