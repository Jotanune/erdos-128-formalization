import Main_MarkedBill
import Main_MinCut
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open PentagonGluing

noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

theorem mixed_probability (π : V X) (ν : V Y) (p : capacities π) (v : capacities ν)
    {x y : ℝ} (xp : 0≤x) (yp : 0≤y) (total : x+y=1) : capacities (mixedMass x y π ν) := by
  constructor
  · intro i;cases i with
    | inl a => exact mul_nonneg xp (p.1 a)
    | inr b => exact mul_nonneg yp (v.1 b)
  · rw [Fintype.sum_sum_type]
    change (∑ i,x*π i)+(∑ j,y*ν j)=1
    rwa [←mul_sum,←mul_sum,p.2,v.2,mul_one,mul_one]

theorem true_cut_cost {I : Type} [Fintype I] [DecidableEq I] (A : M I) (w u : V I)
    (sign : ∀ i,u i=1 ∨ u i= -1) :
    signedCost A w u=insideCost A w (univ.filter (fun i=>u i=1)) := by
  let c := univ.filter (fun i=>u i=1)
  have f : signedShore w u=shore w c := by
    funext i;rcases sign i with h|h <;> norm_num [signedShore,shore,c,h]
  have g : otherShore w u=shore w cᶜ := by
    funext i;rcases sign i with h|h <;> norm_num [otherShore,shore,c,h]
  unfold signedCost;rw [f,g];rfl

/-- Both necessary inequalities use the same physical incidence matrix, the same residuals,
and the same two independent references. -/
theorem marked_necessary [DecidableEq X] [DecidableEq Y] (P : X→X→Bool) (Q : Y→Y→Bool)
    (R : X→Y→Bool) (ps : ∀ i j,P i j=P j i) (qs : ∀ i j,Q i j=Q j i)
    (π : V X) (ν δ : V Y) (p : capacities π) (v : capacities ν) (d : capacities δ)
    {x y T : ℝ} (xp : 0≤x) (yp : 0≤y) (total : x+y=1) (tp : 0<T)
    (small : ∀ i j,P i j=true → ∀ u,¬(R i u=true ∧ R j u=true))
    (large : ∀ i j,Q i j=true → ∀ a,¬(R a i=true ∧ R a j=true)) :
    let S i j := signedBit (R i j)
    let K := gram π S
    let h j := average π (fun a=>S a j)
    let m i := average ν (S i)
    let L := average π (fun a=>average ν (fun j=>bit (R a j)))
    let M := average π (fun i=>|m i|)
    let H := average δ (fun j=>|h j|)
    let purity := average δ (fun u=>average ν (fun j=>(K u j)^2))
    let Ax := pairSum π (fun i j=>bit (P i j)*average δ (fun u=>bit (!(R i u) && !(R j u))))
    let By := pairSum ν (fun i j=>bit (Q i j)*average π (fun a=>neither R a i j))
    let A := blockGraph (fun i j=>bit (P i j)) (fun i j=>bit (Q i j)) (fun i j=>bit (R i j))
    let w := mixedMass x y π ν
    let C := x^2/2*Ax+y^2/2*By+x*y*(L/2-(purity-M*H)/4)
    let b := min (y*M+x*H) (max 0 (energy A w-4*T)/(4*T))
    T≤beta A w → ∀ lower : ℝ, (∀ s,lower ≤ insideCost A w s) →
      lower≤C ∧ 2*T≤C+max 0 (energy A w-4*T)*b-2*T*b^2 := by
  intro S K h m L M H purity Ax By A w C b bad lower lb
  let μ := productLaw π δ
  let Z := average μ (fun z=>|average w (markSign R z)|)
  let cost := average μ (fun z=>signedCost A w (markSign R z))
  let bias := average δ (fun u=>average π (fun a=>m a*S a u*h u))
  have prob : capacities μ := product_probability p d
  have eq : cost=x^2/2*Ax+y^2/2*By+x*y*(L/2-(purity+bias)/4) := marked_cost P Q R π ν δ p d x y small large
  have err : |bias|≤M*H := crossing_bias R π δ p d m h
  have up : cost≤C := by
    rw [eq];apply add_le_add_left;apply mul_le_mul_of_nonneg_left _ (mul_nonneg xp yp)
    linarith only [(abs_le.mp err).1]
  have low : lower≤cost := by
    have each (z : X×Y) : lower≤signedCost A w (markSign R z) := by
      rw [true_cut_cost _ _ _ (true_mark R z)];exact lb _
    have est := sum_le_sum (s:=univ) (fun z _=>mul_le_mul_of_nonneg_left (each z) (prob.1 z))
    rw [←sum_mul,prob.2,one_mul] at est;exact est
  have sy : symm A := block_symmetry _ _ _ (fun i j=>congrArg bit (ps i j)) (fun i j=>congrArg bit (qs i j))
  have box z i : -1≤markSign R z i ∧ markSign R z i≤1 := by rcases true_mark R z i with k|k <;> rw [k] <;> norm_num
  have needed : 2*T≤cost+(energy A w-4*T)*Z-2*T*Z^2 :=
    signed_random_lottery A sy w (mixed_probability π ν p v xp yp total) tp.le bad μ prob _ box
  have mz : 0≤Z := sum_nonneg fun z _=>mul_nonneg (prob.1 z) (abs_nonneg _)
  have ceiling : Z≤y*M+x*H := marked_bias_bound R π ν δ p d xp yp
  exact ⟨low.trans up,capped_skew tp mz ceiling (by linarith only [needed,up] : 2*T≤C+(energy A w-4*T)*Z-2*T*Z^2)⟩

end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.mixed_probability
#print axioms SparseHalfSuite.Cuts.true_cut_cost
#print axioms SparseHalfSuite.Cuts.marked_necessary

