import Main_ColoredProportional
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts PentagonGluing
noncomputable section
variable {I Ω : Type} [Fintype I] [Fintype Ω]

theorem mean_purchase_cost (A : M I) (sy : symm A) (B Z : V I) (π : V Ω) (prob : capacities π)
    (g : Ω→V I) (k c : ℝ) (center : ∀ i,average π (fun s=>g s i)=k*Z i) :
    average π (fun s=>energy A (fun i=>B i+c*g s i))=
      energy A B+c*k*form A B Z+c^2*average π (fun s=>energy A (g s)) := by
  classical
  let e s := energy A (g s)
  let f s := form A B (g s)
  have terms s : energy A (fun i=>B i+c*g s i)=energy A B+c*f s+c^2*e s := by
    have bill := R4Rounding.splitCost A sy B (g s) 1 c
    change energy A (fun i=>1*B i+c*g s i)=1^2*energy A B+c^2*energy A (g s)+1*c*form A B (g s) at bill
    simp only [one_mul,one_pow,mul_one] at bill;dsimp [e,f];linarith only [bill]
  have first : average π f=k*form A B Z := by
    dsimp [f];rw [right_average];simp_rw [center];unfold form row
    simp only [mul_left_comm _ k,←mul_sum]
  simp_rw [terms]
  change average π (((fun _=>energy A B)+(fun s=>c*f s))+(fun s=>c^2*e s))=_
  rw [map_add,map_add,avg_constant π prob,avg_scale,avg_scale,first];ring

/-- Each draw has the correct quota and capacities. A cubic bound on its own
internal cost then yields both opposite physical purchase inequalities. -/
theorem centered_purchase_rows (A : M I) (sy : symm A) (X U V : V I)
    (x0 : ∀ i,0≤X i) (u0 : ∀ i,0≤U i) (law : capacities (fun i=>X i+U i+V i))
    (π : Ω→ℝ) (prob : capacities π) (g : Ω→I→ℝ) {t m θ T c : ℝ} (mp : 0<m)
    (th : 0≤θ ∧ θ≤1) (tq : t=1/2-(∑ i,X i)-θ*(∑ i,U i))
    (box : ∀ s i,0≤g s i ∧ g s i≤V i) (quota : ∀ s,(∑ i,g s i)=t)
    (center : ∀ i,average π (fun s=>g s i)=(t/m)*V i)
    (bill : m*average π (fun s=>energy A (g s))≤c*t^3)
    (bad : T≤beta A (fun i=>X i+U i+V i)) :
    let ep := energy A X+θ*form A X U+θ^2*energy A U
    let em := (1-θ)^2*energy A U+(1-θ)*form A U V+energy A V
    let lp := form A X V+θ*form A U V
    let lm := -(1-θ)*form A U V-2*energy A V
    0≤(ep-T)*m+t*lp+c*t^3 ∧ 0≤(em-T)*m+t*lm+c*t^3 := by
  classical
  intro ep em lp lm
  let plus i := X i+θ*U i
  let minus i := (1-θ)*U i+V i
  have one s := colored_halves X U V (g s) law x0 u0 ((quota s).trans tq) (box s) th
  have enforce (B : I→ℝ) (sign : ℝ)
      (member : ∀ s,(fun i=>B i+sign*g s i)∈halves (fun i=>X i+U i+V i)) :
      T≤energy A B+sign*(t/m)*form A B V+sign^2*average π (fun s=>energy A (g s)) := by
    rw [←mean_purchase_cost A sy B V π prob g _ _ center]
    have sum := sum_le_sum (s:=univ) (fun s _=>mul_le_mul_of_nonneg_left (bad.trans (beta_le law (member s))) (prob.1 s))
    simpa only [←sum_mul,prob.2,one_mul] using sum
  have pos := enforce plus 1 (fun s=>by simpa only [plus,one_mul] using (one s).1)
  have neg := enforce minus (-1) (fun s=>by simpa only [minus,neg_one_mul,sub_eq_add_neg] using (one s).2)
  have z := colored_bills A sy X U V θ 0
  have bp : energy A plus=ep := by simpa [plus,ep] using z.1
  have bm : energy A minus=em := by simpa [minus,em] using z.2
  have fp := form_add_left A X U V 1 θ
  have fm := form_add_left A U V V (1-θ) 1
  simp only [one_mul,mul_one] at fp fm
  change form A plus V=lp at fp
  have conv : -(form A minus V)=lm := by dsimp [lm,energy,R4Rounding.cost];change form A minus V=_ at fm;linarith
  rw [bp,fp] at pos;rw [bm] at neg
  have pp := mul_le_mul_of_nonneg_right pos mp.le
  have mm := mul_le_mul_of_nonneg_right neg mp.le
  have factor (f : ℝ) : (t/m)*f*m=t*f := by field_simp
  have pos' : T*m≤ep*m+t*lp+m*average π (fun s=>energy A (g s)) := by
    simpa only [one_mul,one_pow,mul_one,add_mul,factor,mul_comm m] using pp
  have neg' : T*m≤em*m+t*lm+m*average π (fun s=>energy A (g s)) := by
    calc _ ≤ _ := mm
         _ = _ := by rw [←conv];simp only [add_mul];ring_nf;field_simp;ring
  exact ⟨by linarith only [pos',bill],by linarith only [neg',bill]⟩
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.mean_purchase_cost
#print axioms SparseHalfSuite.ColoredCuts.centered_purchase_rows
