import Main_CubicEdges
open Finset R3Spectral
namespace SparseHalfSuite.CubicLaw
open Cuts
noncomputable section
variable {I : Type} [Fintype I]

theorem edge_nonneg (A : M I) (pos : ∀ i j,0≤A i j) (a : V I) (law : capacities a) (F : V (I×I))
    (hf : ∀ i j,0<a i → 0<a j → 0≤F (i,j)) : 0≤edgeMean A a F := by
  apply sum_nonneg;intro p _
  rcases (law.1 p.1).eq_or_lt with z|l
  · simp [←z]
  rcases (law.1 p.2).eq_or_lt with z|r
  · simp [←z]
  exact mul_nonneg (mul_nonneg (mul_nonneg l.le r.le) (pos _ _)) (hf _ _ l r)

theorem weighted_degree_bounds (A : M I) (tf : R4Sphere.TF A) (a : V I) (law : capacities a)
    {t : ℝ} (cap : ∀ i,0<a i → row A a i≤t) :
    let d := row A a
    let k := average a d
    let m₂ := average a (fun i=>(d i)^2)
    let S := edgeMean A a (fun p=>d p.1*d p.2)
    (-(t-k)*(m₂-k^2) ≤ S-k*m₂) ∧ ((2*t-k)*m₂-t^2*k ≤ S-k*m₂) := by
  intro d k m₂ S
  let f i := d i-k
  let B := edgeMean A a (fun p=>f p.1*f p.2)
  have nn i j : 0≤A i j := by rcases tf.entries i j with v|v <;> simp [v]
  have sym := tf.symmetry
  let F (c : ℝ) (p : I×I) := (c-d p.1)*(c-d p.2)
  have linear (c : ℝ) : edgeMean A a (F c)=c^2*k-2*c*m₂+S := by
    let l (p : I×I) := d p.1
    let r (p : I×I) := d p.2
    let pair (p : I×I) := d p.1*d p.2
    have left : edgeMean A a l=m₂ := by simpa [l,m₂,pow_two] using edge_left A a d
    have right : edgeMean A a r=m₂ := by simpa [r,m₂,pow_two] using edge_right A sym a d
    have expand : F c=(fun _=>c^2)-(fun p=>c*l p)-(fun p=>c*r p)+pair := by
      funext p;change (c-d p.1)*(c-d p.2)=c^2-c*d p.1-c*d p.2+d p.1*d p.2;ring
    have mul (u : V (I×I)) : edgeMean A a (fun p=>c*u p)=c*edgeMean A a u := (edgeMean A a).map_smul c u
    rw [expand,map_add,map_sub,map_sub,edge_constant,mul,mul,left,right];change c^2*k-c*m₂-c*m₂+S=_;ring
  have Bval : B=k^2*k-2*k*m₂+S := by
    rw [←linear k];apply congrArg (fun h : V (I×I)=>edgeMean A a h);funext p;dsimp [F,f];ring
  have var : average a (fun i=>(f i)^2)=m₂-k^2 := by
    have term i : a i*(f i)^2=a i*(d i)^2-(2*k)*(a i*d i)+k^2*a i := by dsimp [f];ring
    change (∑ i,a i*(f i)^2)=_;simp only [term,sum_add_distrib,sum_sub_distrib,←mul_sum,law.2,mul_one]
    change m₂-2*k*k+k^2=m₂-k^2;ring
  have bound : average a (fun i=>d i*(f i)^2)≤t*(m₂-k^2) := by
    rw [←var];change (∑ i,a i*(d i*(f i)^2))≤t*∑ i,a i*(f i)^2
    rw [mul_sum];apply sum_le_sum;intro i _
    rcases (law.1 i).eq_or_lt with z|p
    · simp [←z]
    · have h := mul_le_mul_of_nonneg_right (cap i p) (mul_nonneg p.le (sq_nonneg (f i)))
      linarith only [h,show a i*(d i*(f i)^2)=d i*(a i*(f i)^2) by ring]
  let V₂ := average a (fun i=>d i*(f i)^2)
  have sum : 0≤2*V₂+2*B := by
    let l (p : I×I) := (f p.1)^2
    let r (p : I×I) := (f p.2)^2
    let pair (p : I×I) := f p.1*f p.2
    have e := edge_nonneg A nn a law (fun p=>(f p.1+f p.2)^2) (fun i j _ _=>sq_nonneg _)
    have expand : (fun p : I×I=>(f p.1+f p.2)^2)=l+r+(fun p=>2*pair p) := by
      funext p;dsimp [l,r,pair];ring
    have left : edgeMean A a l=V₂ := edge_left A a (fun i=>(f i)^2)
    have right : edgeMean A a r=V₂ := edge_right A sym a (fun i=>(f i)^2)
    rw [expand,map_add,map_add,left,right,show edgeMean A a (fun p=>2*pair p)=2*B from (edgeMean A a).map_smul (2:ℝ) pair] at e
    linarith only [e]
  have edges := edge_nonneg A nn a law (F t) (fun i j h l=>mul_nonneg (sub_nonneg.mpr (cap i h)) (sub_nonneg.mpr (cap j l)))
  rw [linear t] at edges
  change V₂≤t*(m₂-k^2) at bound
  exact ⟨by nlinarith only [sum,bound,Bval],by nlinarith only [edges]⟩
end
end SparseHalfSuite.CubicLaw
#print axioms SparseHalfSuite.CubicLaw.edge_nonneg
#print axioms SparseHalfSuite.CubicLaw.weighted_degree_bounds
