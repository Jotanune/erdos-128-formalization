import Main_ForestDirectPhysical
import Main_ForestPriceCap
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem two_cross_averages (A : M I) (sym : symm A) (X ν : V I) {x y : ℝ} (xp : 0<x) :
    let l:=average ν (fun i=>row A X i/x)
    average (fun i=>X i/x) (row A ν)=l ∧ form A ν X/y=(x/y)*l := by
  intro l
  have v : l=form A ν X/x := by
    change (∑ i,ν i*(row A X i/x))=(∑ i,ν i*row A X i)/x
    simp only [div_eq_mul_inv,sum_mul,mul_assoc]
  have u : average (fun i=>X i/x) (row A ν)=form A X ν/x := by
    change (∑ i,(X i/x)*row A ν i)=(∑ i,X i*row A ν i)/x
    simp only [div_eq_mul_inv,sum_mul]
    apply sum_congr rfl;intro j _;ring
  rw [v,u,form_symm sym X ν];refine ⟨rfl,?_⟩;by_cases zero : y=0
  · simp [zero]
  · field_simp;ring

theorem neighbour_moment_ledger (A : M I) (tf : R4Sphere.TF A) (X ν : V I) (xn : ∀ i,0≤X i)
    (law : capacities ν) {x y T : ℝ} (xp : 0<x) (yp : 1/2<y)
    (mx : ∑ i,X i=x) (total : x+y=1) (tp : 0<T) (bad : T≤beta A (fun i=>X i+y*ν i))
    (flip : ∀ i,0<ν i → row A ν i≤row A X i/y) :
    let d:=row A ν
    let W i:=row A X i/x
    let μ:=energy A ν
    let r:=average ν d
    let L:=average ν W
    let p:=1/(2*y)
    let q:=1-p
    let h:=x/y
    let k:=4*T
    let s:=(μ-k*p^2)/q
    let t:=((T-energy A X)/y^2)/q
    let C:=(h*L+μ-t-k*p^2)/p
    let D:=max q (h-t)
    let n:=average ν (fun i=>max 0 (q-d i))
    let J:=average ν (fun i=>d i*(1/2-W i))
    0≤n ∧ n≤q ∧ (4+k)*n^2+(4*(r-q)-(s-2*k*p))*n≤r*(s-r) ∧
    0≤J ∧ h*J≤r*(h/2-t)+C*n-k*n^2 ∧ 0<1-L ∧
    (μ-q*D≤J/(1-L) ∨ t-h*L≤q*(J/(1-L))) := by
  intro d W μ r L p q h k s t C D n J
  have y0 : 0<y := by linarith
  have q0 : 0<q := sub_pos.mpr ((div_lt_one (show 0<2*y by linarith)).mpr (by linarith))
  have D0 := q0.le.trans (le_max_left q (h-t))
  have dn i : 0≤d i := sum_nonneg (fun j _=>mul_nonneg
    (by rcases tf.entries i j with z|o <;> simp [*]) (law.1 j))
  have degree i (hi : 0<ν i) : d i≤D := by
    rcases le_total (d i) q with small|large
    · exact small.trans (le_max_left _ _)
    · exact ((flip i hi).trans (high_degree_price A tf X ν xn law yp mx total bad i large)).trans (le_max_right _ _)
  have interval:=negative_part_range ν d law q0.le (fun i _=>dn i) degree
  have direct:=direct_moment_necessities A tf X ν xn law xp yp mx total tp bad (le_rfl (a:=t))
  have j0:=crossing_defect_nonnegative A tf X ν xn law xp mx
  have guard:=neighbourhood_guard A tf X ν xn law xp yp mx total tp bad D0 degree
  have cross := two_cross_averages (y:=y) A tf.symmetry X ν xp
  dsimp only at guard
  rw [cross.1,cross.2] at guard
  exact ⟨(le_max_left _ _).trans interval.1,interval.2.1,direct.1,j0,direct.2.1,guard⟩
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.two_cross_averages
#print axioms SparseHalfSuite.Cuts.neighbour_moment_ledger
