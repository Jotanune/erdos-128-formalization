import Main_DensityPurchasesPhysical
import Main_SitePurchases
import Main_DensityBernstein
open Finset R3Spectral
namespace SparseHalfSuite.DensityWindow
open Cuts
noncomputable section
variable {I : Type} [Fintype I]

/-- Restrict one independent neighbourhood to the exact mass needed in the scalar calculation. -/
theorem select_trace (A : M I) (tf : R4Sphere.TF A) {w : V I} (hw : capacities w) (X Y : V I)
    (x0 : ∀ i,0≤X i) (y0 : ∀ i,0≤Y i) (split : ∀ i,w i=X i+Y i)
    {x c : ℝ} (mass : (∑ i,X i)=x) (gap : 843/10000≤c) (cross : c≤form A X Y) :
    beta A w<T ∨ ∃ a : ℝ, 0<x ∧ x*a=c ∧ 1/2-x≤a ∧ a<1/2 ∧
      ∃ D : V I, (∀ i,0≤D i ∧ D i≤Y i) ∧ (∑ i,D i)=a ∧ energy A D=0 := by
  classical
  haveI : Nonempty I := by
    by_contra! no
    haveI : IsEmpty I:=⟨fun i=>no ⟨i⟩⟩
    have zero:=hw.2;simp at zero
  obtain ⟨v,_,major⟩:=exists_max_image (univ : Finset I) (row A Y) univ_nonempty
  let W:=row A Y v
  let N:=neighborMass A Y v
  have bn i : 0≤N i ∧ N i≤Y i := by rcases tf.entries v i with e|e <;> simp [N,neighborMass,e,y0 i]
  have wmass : (∑ i,N i)=W:=rfl
  have w0 : 0≤W:=wmass ▸ sum_nonneg (fun i _=>(bn i).1)
  have bound:=sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (major i (mem_univ _)) (x0 i))
  rw [←sum_mul,mass] at bound
  change form A X Y≤x*W at bound
  have prod : 0<x*W:=by linarith only [gap,cross,bound]
  have xp : 0<x:=lt_of_not_ge (fun e=>(not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg e w0)) prod)
  have wp : 0<W:=pos_of_mul_pos_right prod xp.le
  have nind : energy A N=0:=neighbor_zero A tf Y v
  have make (k : ℝ) (k0 : 0≤k) (kw : k≤W) :
      ∃ D : V I, (∀ i,0≤D i ∧ D i≤Y i) ∧ (∑ i,D i)=k ∧ energy A D=0 := by
    let t:=k/W
    have t0:=div_nonneg k0 wp.le
    have t1: t≤1:=(div_le_one wp).mpr kw
    refine ⟨fun i=>t*N i,fun i=>⟨mul_nonneg t0 (bn i).1,(mul_le_of_le_one_left (bn i).1 t1).trans (bn i).2⟩,?_,?_⟩
    · rw [←mul_sum,wmass];exact div_mul_cancel₀ _ wp.ne'
    · simpa only [nind,mul_zero] using R4Rounding.costScale A N t
  by_cases large : 1/2≤W
  · obtain ⟨D,box,half,ind⟩:=make _ (by norm_num) large
    have ok : D∈halves w:=⟨fun i=>⟨(box i).1,by rw [split];linarith only [(box i).2,x0 i]⟩,half⟩
    have low:=(beta_le (A:=A) hw ok).trans_eq ind
    exact Or.inl (lt_of_le_of_lt low (by norm_num [T]))
  let a:=c/x
  have aw : a≤W:=(div_le_iff₀ xp).mpr (by nlinarith only [cross,bound])
  have trace : x*a=c:=by dsimp [a];field_simp
  have am : 1/2-x≤a:=by
    apply le_of_mul_le_mul_left (a:=x) _ xp
    rw [trace];nlinarith only [sq_nonneg (x-1/4),gap]
  exact Or.inr ⟨a,xp,trace,am,aw.trans_lt (lt_of_not_ge large),make _ (div_nonneg (by linarith) xp.le) aw⟩

theorem residual_law {Y D : V I} {n a y : ℝ} (np : 0<n) (nonneg : ∀ i,D i≤Y i)
    (dm : (∑ i,D i)=a) (ym : (∑ i,Y i)=y) (rem : n=y-a) :
    ∃ r : V I, capacities r ∧ ∀ i,Y i=D i+n*r i := by
  let r (i : I):=(Y i-D i)/n
  refine ⟨r,⟨fun i=>div_nonneg (sub_nonneg.mpr (nonneg i)) np.le,?_⟩,?_⟩
  · dsimp [r];simp_rw [div_eq_mul_inv];rw [←sum_mul,sum_sub_distrib,ym,dm,←rem,mul_inv_cancel₀ np.ne']
  · intro i;dsimp [r];field_simp

end
end SparseHalfSuite.DensityWindow
#print axioms SparseHalfSuite.DensityWindow.select_trace
#print axioms SparseHalfSuite.DensityWindow.residual_law
