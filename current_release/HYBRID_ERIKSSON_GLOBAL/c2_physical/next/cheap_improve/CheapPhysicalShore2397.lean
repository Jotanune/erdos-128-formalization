import RootPurchase
import CheapGeometry2397
import CompletedAnchor
import VarianceAndTail
import CheapPhysicalMoment
import Main_SmallCutPhysical
import Main_DiscreteCompletion
open Finset R3Spectral CheapCutTwoRoots
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction Deletion CheapDiscount
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem physical_discount_shores (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E)
    (ir : Irreflexive E) (tf : TriangleFree E) {w : V I}
    (hw : capacities w) (S : Finset I) (smaller : value w S ≤ 1/2)
    (cap : insideCost (matrixOf E) w S ≤ 1/25) (bad : tPrice ≤ beta (matrixOf E) w) :
    let A:=matrixOf E
    let x:=value w S
    let y:=1-x
    let k:=1/2-x
    let X:=shore w S
    let j:=energy A (shore w Sᶜ)
    let i:=insideCost A w S
    let Φ:=3/125-tPrice-(x-2/5)^2*(x/2+3/20)
    let loss:=1/25+x*k/2-tPrice-j
    ∃ (p q:Law I) (f:ℝ),
      (∀ v,X v=x*p.w v) ∧ (∀ v,shore w Sᶜ v=y*q.w v) ∧
      39/100≤x ∧ x≤41/100 ∧ 0≤Φ ∧ 0≤loss ∧ 1/25-loss ≤ i ∧
      0≤f ∧ f≤1 ∧ loss*x=f*Φ ∧
      let μ:=energy A q.w
      let r:=2*μ
      let t:=1-1/(2*y)
      let s:=(μ-tPrice/y^2)/t
      y^2*μ=j ∧ 4*tPrice≤μ ∧ μ≤203/2000 ∧ E2 q A=r ∧
      (s-r)*(y^2*k)=(1-f)*Φ ∧
      (∀ γ:ℝ, γ≤1 → (∀ v,degrees q A v≤t →
        0≤4*tPrice*(1-degrees q A v)^2-μ+s*degrees q A v+(1-γ)*(degrees q A v-r)^2) →
        γ*q.E (fun v=>(degrees q A v-r)^2)≤r*(s-r)) ∧
      (∀ v,let n:=neighborMass A q.w v
           let d:=∑ h,n h
           let a:=1/(2*y)
           let c:=((tPrice-energy A X)/y^2)/t
           c*d+max 0 (t-d)/a*(c-form A q.w X/y-μ+a*4*tPrice*(1-d))≤form A n X/y) := by
  intro A x y k X j i Φ loss
  let Y:=shore w Sᶜ
  let u:=energy A X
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
  change tPrice≤beta A w at bad
  have upper:x<1/2 := by
    by_contra! no
    have bound:=cut_lottery A tr.symmetry hw S mx smaller
    rw [le_antisymm smaller no] at bound
    norm_num at bound
    change insideCost A w S≤1/25 at cap
    dsimp [tPrice] at bad
    linarith
  have big:1/2<y := by dsimp [y];linarith
  have yp:0<y := by linarith
  have prop:=proportional_shore A tr.symmetry hw Sᶜ my big.le bad
  change 4*tPrice*y^2≤j at prop
  have lower:1/3≤x := by
    by_contra! short
    have m:0≤y-2/3 := by dsimp [y];linarith
    dsimp [tPrice] at prop
    nlinarith only [prop,cut,u0,mul_nonneg m (by linarith : 0≤y+2/3)]
  have xp:0<x := by linarith
  have restore:=shore_envelope sy ir tf hw Completion.discrete_completion_proved S (x:=x) rfl lower smaller
  change beta A w≤u+cutEnvelope x at restore
  have jcap:=small_cut_density (x:=x) (j:=j) (by linarith only [cut,u0]) (by dsimp [tPrice] at bad;linarith only [bad,restore,cut])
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
  have viol:tPrice≤beta A (fun v=>X v+y*q.w v) := split ▸ bad
  let t:=1-1/(2*y)
  let s:=(μ-tPrice/y^2)/t
  have tpay:t*y=1/2-x := by dsimp [t,y];field_simp;ring
  have tp:0<t := by apply pos_of_mul_pos_left (b:=y) _ yp.le;rw [tpay];linarith
  have gap:=low_gap (M:=(203/2000:ℝ)) (by norm_num [tPrice]:0≤tPrice) budget (by norm_num [tPrice]) (1/10000000) (by norm_num [tPrice])
  have law0:=pure_moment_guard A tr X q.w x0 law big (by norm_num [tPrice]) eqm viol (by linarith only [gap])
  change 0≤(μ*(1-2*t)-tPrice/y^2)/t at law0
  have algebra:(s-2*μ)*(y^2*(1/2-x))=x*j-tPrice*y := by
    rw [←normalized,←tpay];dsimp only [s];field_simp [tp.ne',yp.ne']
    dsimp [t,y];field_simp;ring
  have s0:0≤s-2*μ := by
    have eq1:s-2*μ=(μ*(1-2*t)-tPrice/y^2)/t := by dsimp [s];field_simp;ring
    rwa [eq1]
  have keep:j+tPrice ≤ i+cutEnvelope x := by change j+tPrice≤(u+j)+_;linarith only [bad,restore]
  obtain ⟨lx,hx,ph,loss0,ix,f,f0,f1,frac,rem⟩:=geometry_fraction lower upper cap keep algebra s0
  have rd v:degrees q A v=row A q.w v := by
    apply sum_congr rfl;intro z _;ring
  have den:E2 q A=2*μ := by
    change (∑ v,q.w v*degrees q A v)=2*μ
    simp only [rd,μ,energy,R4Rounding.cost,form];ring
  have mu0:4*tPrice≤μ := by
    apply le_of_mul_le_mul_left (a:=y^2) _ (sq_pos_of_pos yp)
    nlinarith only [normalized,prop]
  refine ⟨p,q,f,xw,yw,lx,hx,ph,loss0,ix,f0,f1,frac,normalized,mu0,budget,den,rem,?_,?_⟩
  · intro γ γ1 guard
    let e:=neighborField A q.w (row A q.w)
    apply variance_bound q (degrees q A) e den _ γ1 _ _ guard
    · have eq:=neighbor_expectation A tr.symmetry q.w (row A q.w)
      change (∑ v,q.w v*e v)=∑ v,q.w v*degrees q A v^2
      rw [show (∑ v,q.w v*e v)=∑ v,q.w v*row A q.w v*row A q.w v from eq]
      apply sum_congr rfl;intro v _;rw [rd];ring
    · intro v le
      rw [rd] at le ⊢
      exact ((physical_site A tr X q.w x0 law big eqm viol v).1 le).1
    · intro v lt
      rw [rd] at lt ⊢
      have pay:=((physical_site A tr X q.w x0 law big eqm viol v).2 lt.le).1
      change e v≤row A q.w v*(μ-4*tPrice*(1/(2*y))^2)/t at pay
      have id2:4*tPrice*(1/(2*y))^2=tPrice/y^2 := by field_simp;ring
      rw [id2] at pay
      rw [mul_div_assoc,mul_comm] at pay;exact pay
  · intro v;exact physical_completed_anchor A tr X q.w x0 law big eqm viol v
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.physical_discount_shores

