import Main_ColoredCubicRows
import Main_ColoredProportional
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts CubicLaw
noncomputable section
variable {I : Type} [Fintype I]

/-- With an independent deleted class, both the uniform fraction and
the centred random purchase use the same residual and its complement. -/
theorem residual_budgets (A : M I) (tf : R4Sphere.TF A) (X U V : V I)
    (xn : ∀ i,0≤X i) (un : ∀ i,0≤U i) (vn : ∀ i,0≤V i)
    (law : capacities (fun i=>X i+U i+V i)) {m t T : ℝ} (mass : (∑ i,V i)=m)
    (mp : 0<m) (quota : 0≤t ∧ t≤m) (target : t=1/2-∑ i,X i) (stable : energy A U=0)
    (bi : DiscreteParts 2 (1/16)) (tri : DiscreteParts 3 (1/36))
    (bad : T≤beta A (fun i=>X i+U i+V i)) :
    let j:=energy A (fun i=>U i+V i)
    let e:=energy A V
    let u:=energy A X
    let c:=form A X V
    0≤(u-T)*m^2+t*m*c+t^2*e ∧ 0≤(j-T)*m^2-t*m*(j+e)+t^2*e ∧
    0≤(u-T)*m+t*c+(163/500)*t^3 ∧ 0≤(j-T)*m-t*(j+e)+(163/500)*t^3 := by
  classical
  intro j e u c
  have join : j=form A U V+e := by
    have bill:=(colored_bills A tf.symmetry X U V 0 0).2
    simpa [j,e,stable] using bill
  have tq : t=1/2-(∑ i,X i)-0*(∑ i,U i):=by simpa using target
  obtain ⟨Ω,fin,π,g,prob,box,quota',center,bill⟩:=shore_law A tf V vn mass mp quota bi tri
  letI : Fintype Ω:=fin
  have cent:=centered_purchase_rows A tf.symmetry X U V xn un law π prob g mp (θ:=0) (by norm_num) tq box quota' center bill bad
  simp [stable] at cent
  let p:=t/m
  obtain ⟨range,total⟩:=proportional_profile V vn mass mp quota
  have half:=colored_halves X U V (fun i=>p*V i) law xn un (total.trans tq) range (by norm_num : (0:ℝ)≤0 ∧ (0:ℝ)≤1)
  have plus:=bad.trans (beta_le law half.1)
  have minus:=bad.trans (beta_le law half.2)
  have eq:(fun i=>(1-(0:ℝ))*U i+V i-p*V i)=(fun i=>(1-(0:ℝ))*U i+(1-p)*V i):=by funext i;ring
  rw [eq] at minus
  obtain ⟨first,second⟩:=colored_bills A tf.symmetry X U V 0 p
  rw [first] at plus;rw [second] at minus
  simp [stable] at plus minus
  have scale (b l : ℝ) (cost : T≤b+p*l+p^2*e) : 0≤(b-T)*m^2+t*m*l+t^2*e := by
    have h:=mul_le_mul_of_nonneg_right cost (sq_nonneg m)
    have identity : (b+p*l+p^2*e)*m^2=b*m^2+t*m*l+t^2*e:=by dsimp only [p];field_simp;ring
    rw [identity] at h;linarith
  have forward:=scale u c plus
  have backward:=scale (form A U V+e) (-form A U V-2*e) minus
  refine ⟨forward,?_,cent.1,?_⟩
  · rw [join];linarith only [backward]
  · rw [join];dsimp only [e];linarith only [cent.2]
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.residual_budgets
