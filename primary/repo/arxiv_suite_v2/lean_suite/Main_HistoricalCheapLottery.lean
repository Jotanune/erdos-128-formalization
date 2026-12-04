import Main_HistoricalCheapMarks
import Main_MarkedLottery
open Finset R3Spectral
namespace SparseHalfSuite.CheapHistorical
open Cuts PentagonGluing
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem discard_bill (P : X→X→Bool) (R : X→Y→Bool) (π : V X) (p : capacities π) (ν : V Y) (v : capacities ν) :
    pairSum π (fun i j=>bit (P i j)*average ν (fun k=>bit (!(R i k) && !(R j k))))≤
    pairSum π (fun i j=>bit (P i j)) := by
  apply sum_le_sum;intro z _
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (p.1 _) (p.1 _))
  apply mul_le_of_le_one_right (by cases b : P z.1 z.2 <;> norm_num [b,bit])
  exact average_cap ν v _ 1 (fun k _=>by cases R z.1 k <;> cases R z.2 k <;> norm_num [bit])

theorem lottery_exclusion [DecidableEq X] [DecidableEq Y] (P : X→X→Bool) (Q : Y→Y→Bool) (R : X→Y→Bool)
    (ps : ∀ i j,P i j=P j i) (qs : ∀ i j,Q i j=Q j i) (π : V X) (ν : V Y) (p : capacities π) (v : capacities ν)
    (small : ∀ i j,P i j=true → ∀ u,¬(R i u=true ∧ R j u=true))
    (large : ∀ i j,Q i j=true → ∀ a,¬(R a i=true ∧ R a j=true))
    {x y m : ℝ} (xl : 49/125≤x) (xh : x≤2/5) (ym : x+y=1) (mh : m≤y/2+7/25000) :
    let S a i:=signedBit (R a i)
    let L:=average π (fun a=>average ν (fun i=>bit (R a i)))
    let A:=blockGraph (fun i j=>bit (P i j)) (fun i j=>bit (Q i j)) (fun i j=>bit (R i j))
    let w:=mixedMass x y π ν
    x^2/2*pairSum π (fun i j=>bit (P i j))≤1511/500000 →
    energy A w≤3/80+x*m → y*L=m →
    average π (fun a=>|average ν (S a)|)≤2/625 →
    average ν (fun i=>|average π (fun a=>S a i)|)≤57/1000 →
    93/500≤pairSum ν (fun i j=>bit (Q i j)) →
    average π (localResidual ν Q R)≤37/100000 →
    23/1000≤beta A w → False := by
  intro S L A w inside budget mean lm hm density residual bad
  let T : ℝ:=23/1000
  let M:=average π (fun a=>|average ν (S a)|)
  let H:=average ν (fun i=>|average π (fun a=>S a i)|)
  let G:=average ν (fun i=>average ν (fun j=>(gram π S i j)^2))
  let Ax:=pairSum π (fun i j=>bit (P i j)*average ν (fun k=>bit (!(R i k) && !(R j k))))
  let By:=pairSum ν (fun i j=>bit (Q i j)*average π (fun a=>neither R a i j))
  let c:=x^2/2*Ax+y^2/2*By+x*y*(L/2-(G-M*H)/4)
  let excess:=max 0 (energy A w-4*T)
  let b:=min (y*M+x*H) (excess/(4*T))
  have g : 9/25≤G:=gram_bound π p ν v R Q large density residual
  have xp : 0≤x:=by linarith
  have yp : 3/5≤y:=by linarith
  have yu : y≤76/125:=by linarith
  have H0 : 0≤H:=sum_nonneg (fun i _=>mul_nonneg (v.1 i) (abs_nonneg _))
  have u := (mul_le_mul_of_nonneg_left (discard_bill P R π p ν v) (show 0≤x^2/2 by positivity)).trans inside
  change x^2/2*Ax≤1511/500000 at u
  have byy:=mean_root_residual π ν Q R
  change average π (localResidual ν Q R)=By/2 at byy
  have jcap : y^2/2*By≤7/50000 := by
    have pay := mul_le_mul_of_nonneg_left (byy.symm.le.trans residual) (sq_nonneg y)
    nlinarith only [pay,pow_le_pow_left₀ (by linarith : 0≤y) yu 2]
  have prod := mul_le_mul lm hm H0 (by norm_num : (0:ℝ)≤2/625)
  have disc := mul_le_mul_of_nonneg_left (sub_le_sub g prod) (mul_nonneg xp (by linarith : 0≤y))
  have xy:=mul_le_mul xl yp (by norm_num : (0:ℝ)≤3/5) xp
  have cross := mul_le_mul_of_nonneg_left mh xp
  have cross_limit := mul_le_mul xh (show y/2+7/25000≤76/250+7/25000 by linarith) (by linarith : 0≤y/2+7/25000) (by norm_num : (0:ℝ)≤2/5)
  have cc : c≤43/1000 := by
    dsimp only [c]
    have xyL : x*y*L=x*m := by rw [←mean];ring
    change M*H≤(2/625)*(57/1000) at prod
    nlinarith only [u,jcap,disc,xy,xyL,cross,cross_limit]
  have ex : excess≤17/250 := max_le (by norm_num) (by dsimp only [T];linarith only [budget,cross,cross_limit])
  have b1:=min_le_left (y*M+x*H) (excess/(4*T))
  have capb : b≤1/40:=by
    have one := mul_le_mul_of_nonneg_left lm (show 0≤y by linarith)
    have two := mul_le_mul_of_nonneg_left hm xp
    change b≤y*M+x*H at b1
    change y*M≤y*(2/625) at one
    change x*H≤x*(57/1000) at two
    linarith only [b1,yu,xh,one,two]
  have err := mul_le_mul_of_nonneg_left capb (le_max_left 0 (energy A w-4*T))
  classical
  obtain ⟨Z,_,best⟩:=exists_min_image (univ : Finset (Finset (X⊕Y))) (insideCost A w) univ_nonempty
  have forced:=(marked_necessary P Q R ps qs π ν ν p v v xp (by linarith) ym (by norm_num : 0<T)
    small large bad (insideCost A w Z) (fun U=>best U (mem_univ _))).2
  change 2*T≤c+excess*b-2*T*b^2 at forced
  change excess*b≤excess*(1/40) at err
  dsimp only [T] at forced
  nlinarith only [cc,ex,err,forced,sq_nonneg b]

end
end SparseHalfSuite.CheapHistorical
#print axioms SparseHalfSuite.CheapHistorical.discard_bill
#print axioms SparseHalfSuite.CheapHistorical.lottery_exclusion
