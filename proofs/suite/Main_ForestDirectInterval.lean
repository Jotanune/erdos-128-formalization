import Main_ForestSquaredMoments
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I]

theorem negative_part_range (ν d : V I) (law : capacities ν) {q u : ℝ} (q0 : 0≤q)
    (dn : ∀ i,0<ν i → 0≤d i) (du : ∀ i,0<ν i → d i≤u) :
    let n := average ν (fun i=>max 0 (q-d i))
    let r := average ν d
    max 0 (q-r)≤n ∧ n≤q ∧ (q≤u → 0<u → n≤q*(1-r/u)) := by
  intro n r
  let w i := max 0 (q-d i)
  have lower := sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (le_max_right 0 (q-d i)) (law.1 i))
  simp only [mul_sub,sum_sub_distrib,←sum_mul,law.2,one_mul] at lower
  refine ⟨max_le (sum_nonneg (fun i _=>mul_nonneg (law.1 i) (le_max_left _ _))) lower,
    average_cap ν law w q (fun i hi=>max_le q0 (sub_le_self _ (dn i hi))),?_⟩
  intro large pos
  have point i (hi : 0<ν i) : u*w i≤q*(u-d i) := by
    rcases le_total (d i) q with small|big
    · simp only [w,max_eq_right (sub_nonneg.mpr small)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr large) (dn i hi)]
    · simp only [w,max_eq_left (sub_nonpos.mpr big),mul_zero]
      exact mul_nonneg q0 (sub_nonneg.mpr (du i hi))
  have bound := average_cap ν law (fun i=>u*w i+q*d i) (q*u) (fun i hi=>by linarith only [point i hi])
  change (∑ i,ν i*(u*w i+q*d i))≤q*u at bound
  have terms i : ν i*(u*w i+q*d i)=u*(ν i*w i)+q*(ν i*d i) := by ring
  simp only [terms,sum_add_distrib,←mul_sum] at bound
  change u*n+q*r≤q*u at bound
  apply le_of_mul_le_mul_right (a:=u) _ pos
  have id : q*(1-r/u)*u=q*u-q*r := by field_simp;ring
  rw [id];linarith only [bound]

def vertexOn (lo hi v : ℝ) := max lo (min hi v)

/-- Exact extrema of the two scalar quadratics on a closed interval. -/
theorem vertex_min {a b l u x : ℝ} (apos : 0<a) (lo : l≤x) (hi : x≤u) :
    let z := vertexOn l u (-b/(2*a))
    a*z^2+b*z≤a*x^2+b*x := by
  intro z
  let v := -b/(2*a)
  have eq : 2*a*v= -b := by dsimp [v];field_simp;ring
  have compare : (x-z)*(x+z-2*v)≥0 := by
    rcases le_total v l with ll|ll
    · have h : z=l := max_eq_left ((min_le_right _ _).trans ll)
      rw [h];exact mul_nonneg (sub_nonneg.mpr lo) (by linarith only [lo,ll])
    · rcases le_total u v with uu|uu
      · have h : z=u := by change max l (min u v)=_;rw [min_eq_left uu,max_eq_right (lo.trans hi)]
        rw [h];exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hi) (by linarith only [hi,uu])
      · have h : z=v := by change max l (min u v)=_;rw [min_eq_right uu,max_eq_right ll]
        rw [h];nlinarith only [sq_nonneg (x-v)]
  have scale := mul_nonneg apos.le compare
  nlinarith only [scale,congrArg (fun s : ℝ=>s*x) eq,congrArg (fun s : ℝ=>s*z) eq]

theorem vertex_max {a b l u x : ℝ} (apos : 0<a) (lo : l≤x) (hi : x≤u) :
    let z := vertexOn l u (b/(2*a))
    b*x-a*x^2≤b*z-a*z^2 := by
  have bound := vertex_min (b:=-b) apos lo hi
  simp only [neg_neg] at bound;dsimp only at bound ⊢;linarith only [bound]
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.negative_part_range
#print axioms SparseHalfSuite.Cuts.vertex_min
#print axioms SparseHalfSuite.Cuts.vertex_max
