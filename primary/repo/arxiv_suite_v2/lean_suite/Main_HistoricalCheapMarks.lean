import Main_HistoricalCheapJensen
import Main_ForestUniformPurity
import Main_ReferenceSkew
import Main_SignLaw
open Finset R3Spectral
namespace SparseHalfSuite.CheapHistorical
open Cuts
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem biases (π : V X) (p : capacities π) (ν : V Y) (v : capacities ν) (R : X→Y→Bool)
    {m y : ℝ} (yl : 3/5≤y) (ml : y/2-1/2500≤m) (mh : m≤y/2+7/25000) :
    let l a:=average ν (fun i=>bit (R a i))
    let W i:=average π (fun a=>bit (R a i))
    (∀ a,0<π a→y*l a≤y/2+7/25000) →
    average ν W=m/y → average ν (fun i=>(W i)^2)-(m/y)^2≤1/1250 →
    average π (fun a=>|average ν (fun i=>signedBit (R a i))|)≤2/625 ∧
    average ν (fun i=>|average π (fun a=>signedBit (R a i))|)≤57/1000 := by
  intro l W upper avg var
  have yp : 0<y:=by linarith
  let f a:=average ν (fun i=>signedBit (R a i))
  have fa a : f a=2*l a-1:=marked_sign_mean ν v (R a)
  have fmean : average π f=2*(m/y)-1 := by
    have la : average π l=average ν W:=avg_swap π ν (fun a i=>bit (R a i))
    rw [funext fa,show (fun a=>2*l a-1)=(fun a=>2*l a)+fun _=>-1 by funext a;simp only [Pi.add_apply];ring,
        map_add,avg_scale,avg_constant π p,la,avg];ring
  have ceiling a (pos : 0<π a) : f a≤(14/25000)/y:=by
    rw [fa];apply (le_div_iff₀ yp).mpr;nlinarith only [upper a pos]
  have first:=(mean_skew π p f fmean ceiling).2
  rw [max_eq_right (by positivity : 0≤(14/25000)/y)] at first
  have cap : 1-2*(m/y)+2*((14/25000)/y)≤2/625 := by
    apply le_of_mul_le_mul_right (a:=y) _ yp
    rw [show (1-2*(m/y)+2*((14/25000)/y))*y=y-2*m+28/25000 by field_simp;ring]
    linarith
  refine ⟨first.trans cap,?_⟩
  let g i:=2*W i-1
  have gi i : average π (fun a=>signedBit (R a i))=g i:=marked_sign_mean π p (fun a=>R a i)
  simp_rw [gi]
  have moment : average ν (fun i=>(g i)^2)=4*average ν (fun i=>(W i)^2)-4*(m/y)+1:=by
    have id : (fun i=>(g i)^2)=((fun i=>4*(W i)^2)-(fun i=>4*W i))+(fun _=>1):=by
      funext i;change (2*W i-1)^2=4*(W i)^2-4*W i+1;ring
    rw [id,map_add,map_sub,avg_scale,avg_scale,avg_constant ν v,avg]
  have lo : -(1/1500)≤m/y-1/2:=by
    have := (le_div_iff₀ yp).mpr (show (1/2-1/1500)*y≤m by linarith)
    linarith only [this]
  have hi : m/y-1/2≤1/1500 := by
    have := (div_le_iff₀ yp).mpr (show m≤(1/2+1/1500)*y by linarith)
    linarith only [this]
  have sq:=sq_le_sq' lo hi
  have total : average ν (fun i=>(g i)^2)≤(57/1000)^2:=by nlinarith only [var,moment,sq]
  have rms:=SignLaw.rms ν (fun i=>|g i|) v
  change average ν (fun i=>|g i|)≤Real.sqrt (average ν (fun i=>|g i|^2)) at rms
  simpa only [sq_abs] using rms.trans ((Real.sqrt_le_iff.mpr ⟨by norm_num,by simpa only [sq_abs] using total⟩))

theorem gram_bound (π : V X) (p : capacities π) (ν : V Y) (v : capacities ν) (R : X→Y→Bool) (Q : Y→Y→Bool)
    (admissible : ∀ i j,Q i j=true → ∀ a,¬ (R a i=true ∧ R a j=true))
    (dense : 93/500≤pairSum ν (fun i j=>bit (Q i j))) (rem : average π (localResidual ν Q R)≤37/100000) :
    9/25≤average ν (fun i=>average ν (fun j=>(gram π (fun a k=>signedBit (R a k)) i j)^2)) := by
  classical
  haveI : Nonempty X:=by
    by_contra miss
    letI : IsEmpty X:=not_nonempty_iff.mp miss
    have z:=p.2;simp at z
  obtain ⟨b,_,best⟩:=exists_min_image univ (localResidual ν Q R) univ_nonempty
  have small := sum_le_sum (s:=univ) (fun a _=>mul_le_mul_of_nonneg_left (best a (mem_univ a)) (p.1 a))
  rw [←sum_mul,p.2,one_mul] at small
  have one:=(show localResidual ν Q R b≤average π (localResidual ν Q R) from small).trans rem
  let r:=pairSum ν (fun i j=>bit (Q i j))
  change 93/500≤r at dense
  have pure:=uniform_root_purity π p ν v Q R admissible b one rem (by norm_num) (by change 6*(37/100000)<r;linarith only [dense])
  have lower : 9/25≤2*(r-6*(37/100000))^2/(r-2*(37/100000)):=by
    apply (le_div_iff₀ (by linarith only [dense])).mpr
    nlinarith only [dense,sq_nonneg (r-93/500)]
  have eq (f : Y→Y→ℝ) : pairSum ν f=average ν (fun i=>average ν (f i)):=by
    rw [pair_as_row];congr 1;funext i;apply sum_congr rfl;intro j _;exact mul_comm _ _
  rw [eq (fun i j=>(gram π (fun a z=>signedBit (R a z)) i j)^2)] at pure
  exact lower.trans pure

end
end SparseHalfSuite.CheapHistorical
#print axioms SparseHalfSuite.CheapHistorical.biases
#print axioms SparseHalfSuite.CheapHistorical.gram_bound
