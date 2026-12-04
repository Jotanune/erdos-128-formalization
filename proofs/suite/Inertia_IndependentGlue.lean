import Main_ReferenceLaw
open Finset R3Spectral
namespace SparseHalfSuite.PentagonGluing
open Cuts
noncomputable section
variable {I Ω Λ : Type} [Fintype I] [DecidableEq I] [Fintype Ω] [Fintype Λ]

def productLaw (π : V Ω) (ν : V Λ) (z : Ω×Λ) := π z.1*ν z.2
theorem product_probability {π : V Ω} {ν : V Λ} (p : capacities π) (v : capacities ν) :
    capacities (productLaw π ν) := by
  refine ⟨fun z=>mul_nonneg (p.1 _) (v.1 _),?_⟩
  simp only [productLaw,Fintype.sum_prod_type,←mul_sum,v.2,mul_one,p.2]

theorem product_average (π : V Ω) (ν : V Λ) (F : Ω×Λ→ℝ) :
    average (productLaw π ν) F=average π (fun a=>average ν (fun b=>F (a,b))) := by
  change (∑ e : Ω×Λ,(π e.1*ν e.2)*F e)=∑ a,π a*(∑ b,ν b*F (a,b))
  rw [Fintype.sum_prod_type];simp_rw [mul_sum,mul_assoc]

theorem avg_sum {K : Type} [Fintype K] (π : V Ω) (F : K→Ω→ℝ) :
    average π (fun a=>∑ i,F i a)=∑ i,average π (F i) := by
  change (∑ a,π a*(∑ i,F i a))=∑ i,∑ a,π a*F i a
  simp_rw [mul_sum];rw [sum_comm]

omit [DecidableEq I] in
theorem right_average (ν : V Λ) (A : M I) (f : V I) (g : Λ→V I) :
    average ν (fun b=>form A f (g b))=form A f (fun i=>average ν (fun b=>g b i)) := by
  unfold form row;simp_rw [avg_sum,avg_scale,avg_sum,avg_scale]

theorem independent_cross (π : V Ω) (ν : V Λ) (A : M I) (sy : symm A) (f : Ω→V I) (g : Λ→V I) :
    average (productLaw π ν) (fun z=>form A (f z.1) (g z.2))=
      form A (fun i=>average π (fun b=>f b i)) (fun i=>average ν (fun b=>g b i)) := by
  rw [product_average];simp_rw [right_average]
  let t i := average ν (fun b=>g b i)
  change average π (fun b=>form A (f b) t)=_
  simp_rw [fun b=>form_symm sy (f b) t];rw [right_average,form_symm sy]

theorem centered_join (A : M I) (sy : symm A) (u v : V I) (π : V Ω) (ν : V Λ)
    (pu : capacities u) (pv : capacities v) (prob : capacities π) (law : capacities ν)
    (f : Ω→V I) (g : Λ→V I) (fh : ∀ a,f a∈halves u) (gh : ∀ b,g b∈halves v)
    (fc : ∀ i,average π (fun a=>f a i)=u i/2) (gc : ∀ i,average ν (fun b=>g b i)=v i/2)
    (paidF : average π (fun a=>energy A (f a))≤1/50) (paidG : average ν (fun b=>energy A (g b))≤1/50)
    (interface : form A u v≤4/25) {a b : ℝ} (a0 : 0≤a) (b0 : 0≤b) (total : a+b=1) :
    let w i := a*u i+b*v i
    let h (z : Ω×Λ) i := a*f z.1 i+b*g z.2 i
    (∀ z,h z∈halves w) ∧ (∀ i,average (productLaw π ν) (fun z=>h z i)=w i/2) ∧
      average (productLaw π ν) (fun z=>energy A (h z))≤1/50 ∧ beta A w≤1/50 := by
  intro w h
  have hw : capacities w := ⟨fun i=>add_nonneg (mul_nonneg a0 (pu.1 i)) (mul_nonneg b0 (pv.1 i)),by
    simp only [w,sum_add_distrib,←mul_sum,pu.2,pv.2,mul_one,total]⟩
  have half (z : Ω×Λ) : h z∈halves w := by
    refine ⟨fun i=>⟨add_nonneg (mul_nonneg a0 ((fh z.1).1 i).1) (mul_nonneg b0 ((gh z.2).1 i).1),
      add_le_add (mul_le_mul_of_nonneg_left ((fh z.1).1 i).2 a0) (mul_le_mul_of_nonneg_left ((gh z.2).1 i).2 b0)⟩,?_⟩
    simp only [h,sum_add_distrib,←mul_sum,(fh z.1).2,(gh z.2).2];linarith only [total]
  have addlaw {J : Type} [Fintype J] (p : V J) (l k : V J) :
      average p (fun j=>l j+k j)=average p l+average p k := (average p).map_add l k
  have center i : average (productLaw π ν) (fun z=>h z i)=w i/2 := by
    rw [product_average];dsimp only [h]
    have inner x : average ν (fun z=>a*f x i+b*g z i)=a*f x i+b*(v i/2) := by
      rw [addlaw,avg_constant ν law,avg_scale,gc]
    simp_rw [inner];rw [addlaw,avg_scale,fc,avg_constant π prob]
    dsimp only [w];ring
  have split (z : Ω×Λ) : energy A (h z)=a^2*energy A (f z.1)+b^2*energy A (g z.2)+a*b*form A (f z.1) (g z.2) := R4Rounding.splitCost A sy _ _ a b
  have pureF : average (productLaw π ν) (fun z=>energy A (f z.1))=average π (fun z=>energy A (f z)) := by rw [product_average];simp_rw [avg_constant ν law]
  have pureG : average (productLaw π ν) (fun z=>energy A (g z.2))=average ν (fun z=>energy A (g z)) := by rw [product_average];exact avg_constant π prob (average ν (fun z=>energy A (g z)))
  have cross := independent_cross π ν A sy f g
  simp_rw [fc,gc] at cross
  have fourth : form A (fun i=>u i/2) (fun i=>v i/2)=form A u v/4 := by
    unfold form row;simp only [div_eq_mul_inv,←mul_assoc,←sum_mul];ring_nf;rw [←sum_mul];ring
  have q : average (productLaw π ν) (fun z=>energy A (h z))≤1/50 := by
    simp_rw [split,addlaw,avg_scale,pureF,pureG,cross,fourth]
    have c := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right interface (by norm_num : (0:ℝ)≤4)) (mul_nonneg a0 b0)
    have one := congrArg (fun t : ℝ=>t^2) total
    linarith only [mul_le_mul_of_nonneg_left paidF (sq_nonneg a),mul_le_mul_of_nonneg_left paidG (sq_nonneg b),c,one]
  refine ⟨half,center,q,?_⟩
  have pr := product_probability prob law
  have lo := sum_le_sum (s:=univ) (fun z _=>mul_le_mul_of_nonneg_left (beta_le (A:=A) hw (half z)) (pr.1 z))
  rw [←sum_mul,pr.2,one_mul] at lo;exact lo.trans q
end
end SparseHalfSuite.PentagonGluing
#print axioms SparseHalfSuite.PentagonGluing.product_probability
#print axioms SparseHalfSuite.PentagonGluing.product_average
#print axioms SparseHalfSuite.PentagonGluing.avg_sum
#print axioms SparseHalfSuite.PentagonGluing.right_average
#print axioms SparseHalfSuite.PentagonGluing.independent_cross
#print axioms SparseHalfSuite.PentagonGluing.centered_join
