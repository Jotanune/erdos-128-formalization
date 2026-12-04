import Main_ColoredConvexFloor
import Main_ColoredTangentPrices
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem convex_floor_budget (A : M I) (tf : R4Sphere.TF A) (X ν : V I) (xn : ∀ i,0≤X i) (law : capacities ν)
    {x y T D : ℝ} (xp : 0<x) (yp : 1/2<y) (mass : ∑ i,X i=x) (total : x+y=1) (tp : 0<T)
    (bad : T≤beta A (fun i=>X i+y*ν i)) (dn : 0≤D) (cap : ∀ i,0<ν i → row A ν i≤D) :
    let q:=1-1/(2*y)
    let B:=T/y^2
    let s:=(energy A ν-B)/q
    let δ:=((T-energy A X)/y^2)/q-form A ν X/y
    let k:=max 0 (min (energy A ν-D*q) (δ/q))
    let J:=average ν (fun i=>row A ν i*(1/2-row A X i/x))
    k<s ∧ q*k+B*k/(s-k)≤J := by
  intro q B s δ k J
  let π i:=X i/x
  let a i:=1-row A ν i
  let e i:=energy A (fun j=>ν j-neighborMass A ν i j)
  let F i:=e i/a i
  have prob : capacities π:=⟨fun i=>div_nonneg (xn i) xp.le,by simp only [π,div_eq_mul_inv,←sum_mul,mass,mul_inv_cancel₀ xp.ne']⟩
  have qp : 0<q:=sub_pos.mpr ((div_lt_one (show 0<2*y by linarith)).mpr (by linarith))
  have bp : 0<B:=div_pos tp (sq_pos_of_pos (by linarith))
  have mx : (∑ i,X i)=1-y:=by linarith only [mass,total]
  have point (i : I) :=convex_purchase_pair A tf X ν xn law yp mx tp bad i
  have low (i : I):k≤F i:=single_price_floor A tf X ν xn law yp mx tp bad dn cap i
  have avg : k≤average π F:=by
    rw [←avg_constant π prob k]
    apply sum_le_sum;intro i _;exact mul_le_mul_of_nonneg_left (low i) (prob.1 i)
  have bound:=convex_residual_budget π a F prob bp qp.le (fun i=>(point i).2.1) (fun i=>(point i).2.2.1)
    (fun i=>(point i).2.2.2.1) (le_max_left 0 _) avg
  have prod : (fun i=>a i*F i)=e:=by
    funext i;have pos : 0<a i:=qp.trans (point i).1
    dsimp only [F];field_simp
  have same : e=residual A ν (row A ν) (average ν (row A ν)):=funext (uncovered_energy A tf ν)
  have cost : average π e=J:=by rw [same];exact mean_uncovered A tf.symmetry X ν xp mass
  rw [prod,cost] at bound
  exact ⟨bound.1,bound.2.1⟩
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.convex_floor_budget
