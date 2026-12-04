import Main_ConvexAverages
import Main_ForestMarkBias
open Finset R3Spectral
namespace SparseHalfSuite.CheapHistorical
open Cuts
noncomputable section
variable {I : Type} [Fintype I]

/-- Ordering on the support of a finite probability law. -/
theorem av_mono (π : V I) (law : capacities π) {f g : V I}
    (ord : ∀ i,0<π i→f i≤g i) : average π f≤average π g := by
  apply sum_le_sum;intro i _
  rcases (law.1 i).eq_or_lt with z|p
  · rw [←z,zero_mul,zero_mul]
  · exact mul_le_mul_of_nonneg_left (ord i p) p.le

theorem affine_mean (π : V I) (law : capacities π) (f : V I) (k b : ℝ) :
    average π (fun i=>k*f i+b)=k*average π f+b := by
  change average π ((fun i=>k*f i)+(fun _=>b))=_
  rw [map_add,avg_scale,avg_constant π law]

theorem tangent {v z f B q s : ℝ} (vp : q<v) (zp : q<z) (b0 : 0≤B) (q0 : 0≤q)
    (budget : B≤(v-q)*(s-f)) :
    f≤(s-B/(z-q))+B/(z-q)^2*(v-z) ∧
    v*f≤z*(s-B/(z-q))+(s+B*q/(z-q)^2)*(v-z) := by
  have v0:=q0.trans vp.le
  have gap:=sub_pos.mpr vp
  have gz:=sub_pos.mpr zp
  have pos : 0<(v-q)*(z-q)^2:=mul_pos gap (sq_pos_of_pos gz)
  have fmax : f≤s-B/(v-q) := by
    have d : B/(v-q)≤s-f:=(div_le_iff₀ gap).mpr (by simpa only [mul_comm (s-f) (v-q)] using budget)
    linarith only [d]
  have first : s-B/(v-q)≤s-B/(z-q)+B/(z-q)^2*(v-z) := by
    have eq : (s-B/(z-q)+B/(z-q)^2*(v-z)-(s-B/(v-q)))*((v-q)*(z-q)^2)=B*(v-z)^2 := by field_simp;ring
    apply sub_nonneg.mp;apply nonneg_of_mul_nonneg_left (b:=(v-q)*(z-q)^2) _ pos;rw [eq];positivity
  have second : v*(s-B/(v-q))≤z*(s-B/(z-q))+(s+B*q/(z-q)^2)*(v-z) := by
    have eq : (z*(s-B/(z-q))+(s+B*q/(z-q)^2)*(v-z)-v*(s-B/(v-q)))*((v-q)*(z-q)^2)=B*q*(v-z)^2 := by field_simp;ring
    apply sub_nonneg.mp;apply nonneg_of_mul_nonneg_left (b:=(v-q)*(z-q)^2) _ pos;rw [eq];positivity
  exact ⟨fmax.trans first,(mul_le_mul_of_nonneg_left fmax v0).trans second⟩

theorem mean_residuals (π : V I) (law : capacities π) (a F : V I) {z q B s : ℝ}
    (room : ∀ i,q<a i) (mean : average π a=z) (zp : q<z) (b0 : 0≤B) (q0 : 0≤q)
    (budget : ∀ i,B≤(a i-q)*(s-F i)) :
    average π F≤s-B/(z-q) ∧ average π (fun i=>a i*F i)≤z*(s-B/(z-q)) := by
  let k:=B/(z-q)^2
  let g:=s-B/(z-q)
  have point i:=tangent (room i) zp b0 q0 (budget i)
  have b1:=av_mono π law (f:=F) (g:=fun i=>k*a i+(g-k*z)) (fun i _=>by dsimp only [k,g];linarith only [(point i).1])
  have b2:=av_mono π law (f:=fun i=>a i*F i) (g:=fun i=>(s+B*q/(z-q)^2)*a i+(z*g-(s+B*q/(z-q)^2)*z))
    (fun i _=>by dsimp only [g];linarith only [(point i).2])
  rw [affine_mean π law,mean] at b1 b2
  constructor <;> dsimp only [g,k] at * <;> linarith only [b1,b2]

end
end SparseHalfSuite.CheapHistorical
#print axioms SparseHalfSuite.CheapHistorical.av_mono
#print axioms SparseHalfSuite.CheapHistorical.affine_mean
#print axioms SparseHalfSuite.CheapHistorical.tangent
#print axioms SparseHalfSuite.CheapHistorical.mean_residuals
