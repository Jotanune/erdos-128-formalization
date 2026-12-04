import Main_ConvexEnvelope
import Main_ConvexAverages
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- Convex residual budget with the variance of the actual crossing price.
The expectation on the right is an observable on the large shore alone. -/
theorem physical_convex_budget (A : M I) (tf : R4Sphere.TF A) (X ν : V I)
    (x0 : ∀ i,0≤X i) (law : capacities ν) {x y T : ℝ} (xp : 0<x) (yp : 1/2<y)
    (mx : ∑ i,X i=x) (total : x+y=1) (t0 : 0<T) (bad : T≤beta A (fun i=>X i+y*ν i)) :
    let q := 1-1/(2*y)
    let B := T/y^2
    let s := (energy A ν-B)/q
    let W i := row A X i/x
    let L := average ν W
    let h := x/y
    let δ := (T-energy A X)/y^2/q-h*L
    let U := max 0 (((1-L)*δ+h*(average ν (fun i=>(W i)^2)-L^2))/q)
    let J := average ν (fun i=>row A ν i*(1/2-W i))
    U<s ∧ q*U+B*U/(s-U)≤J ∧
    ∀ t,0≤t → t<s → (q*(s-t)^2+B*s)*U≤J*(s-t)^2+B*t^2 := by
  intro q B s W L h δ U J
  let π i := X i/x
  let a i := 1-row A ν i
  let cost i := energy A (fun j=>ν j-neighborMass A ν i j)
  let F i := cost i/a i
  let z i := form A (neighborMass A ν i) X/y
  let P := (T-energy A X)/y^2
  let S := average ν (fun i=>(W i)^2)
  have prob : capacities π := ⟨fun i=>div_nonneg (x0 i) xp.le,by
    simp only [π,div_eq_mul_inv,←sum_mul,mx,mul_inv_cancel₀ xp.ne']⟩
  have q0 : 0<q := sub_pos.mpr ((div_lt_one (show 0<2*y by linarith)).mpr (by linarith))
  have b0 : 0<B := div_pos t0 (sq_pos_of_pos (by linarith))
  have pair i := convex_purchase_pair A tf X ν x0 law yp (by linarith only [mx,total]) t0 bad i
  have each i : q<a i ∧ 0≤F i ∧ F i<s ∧ B≤(a i-q)*(s-F i) ∧
    P*a i≤q^2*F i+q*(form A ν X/y-z i) := pair i
  obtain ⟨ma,mp,mz⟩ := convex_purchase_averages A tf.symmetry X ν (y:=y) xp mx
  change average π a=1-L at ma
  change form A ν X/y=h*L at mp
  change average π z=h*S at mz
  have raw := sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left (each i).2.2.2.2 (prob.1 i))
  have left i : π i*(P*a i)=P*(π i*a i) := by ring
  have right i : π i*(q^2*F i+q*(form A ν X/y-z i))=
      q^2*(π i*F i)+(q*(form A ν X/y))*π i-q*(π i*z i) := by ring
  simp only [left,right,sum_add_distrib,sum_sub_distrib,←mul_sum,prob.2,mul_one] at raw
  change P*average π a≤q^2*average π F+q*(form A ν X/y)-q*average π z at raw
  rw [ma,mp,mz] at raw
  have gap : q*(δ+h*L)=P := by change q*(P/q-h*L+h*L)=P;rw [sub_add_cancel,mul_comm,div_mul_cancel₀ _ q0.ne']
  have charge : ((1-L)*δ+h*(S-L^2))/q≤average π F := by
    apply (div_le_iff₀ q0).mpr
    apply le_of_mul_le_mul_left (a:=q) _ q0
    rw [←gap] at raw;nlinarith only [raw]
  have fk : 0≤average π F := sum_nonneg (fun i _=>mul_nonneg (prob.1 i) (each i).2.1)
  have uk : U≤average π F := max_le fk charge
  have env := convex_residual_budget π a F prob b0 q0.le (fun i=>(each i).2.1)
    (fun i=>(each i).2.2.1) (fun i=>(each i).2.2.2.1) (le_max_left 0 _) uk
  have prod : (fun i=>a i*F i)=cost := by funext i;dsimp [F];field_simp [(q0.trans (each i).1).ne']
  have same : cost=residual A ν (row A ν) (average ν (row A ν)) := funext (uncovered_energy A tf ν)
  have mj : average π cost=J := by rw [same];exact mean_uncovered A tf.symmetry X ν xp mx
  rw [prod,mj] at env
  refine ⟨env.1,env.2.1,?_⟩
  intro t tz ts
  exact (mul_le_mul_of_nonneg_left uk (add_nonneg (mul_nonneg q0.le (sq_nonneg _))
    (mul_nonneg b0.le (tz.trans ts.le)))).trans (env.2.2 t tz ts)
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.physical_convex_budget
