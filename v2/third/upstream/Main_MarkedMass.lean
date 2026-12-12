import Main_SignedLottery
import Inertia_IndependentGlue
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open PentagonGluing
noncomputable section
variable {X Y : Type} [Fintype X] [Fintype Y]

def blockGraph (P : M X) (Q : M Y) (R : X→Y→ℝ) : M (X⊕Y)
  | .inl a,.inl b => P a b
  | .inr i,.inr j => Q i j
  | .inl a,.inr j => R a j
  | .inr i,.inl b => R b i

def mixedMass (x y : ℝ) (π : V X) (ν : V Y) : V (X⊕Y) := Sum.elim (fun i=>x*π i) (fun j=>y*ν j)
def markSign (R : X→Y→Bool) (z : X×Y) : V (X⊕Y) :=
  Sum.elim (fun a=> -signedBit (R z.1 z.2)*signedBit (R a z.2)) (fun v=>signedBit (R z.1 v))

omit [Fintype X] [Fintype Y] in theorem true_mark (R : X→Y→Bool) (z : X×Y) (i : X⊕Y) : markSign R z i=1 ∨ markSign R z i= -1 := by
  cases i with
  | inl a => cases e : R z.1 z.2 <;> cases f : R a z.2 <;> norm_num [markSign,e,f,signedBit,bit]
  | inr b => cases f : R z.1 b <;> norm_num [markSign,f,signedBit,bit]

theorem marked_imbalance (R : X→Y→Bool) (π : V X) (ν : V Y) (x y : ℝ) (z : X×Y) :
    average (mixedMass x y π ν) (markSign R z)=
      y*average ν (fun i=>signedBit (R z.1 i))-x*signedBit (R z.1 z.2)*average π (fun b=>signedBit (R b z.2)) := by
  change (∑ i,mixedMass x y π ν i*markSign R z i)=_
  rw [Fintype.sum_sum_type]
  let s := signedBit (R z.1 z.2)
  have left (a : X) : mixedMass x y π ν (.inl a)*markSign R z (.inl a)=(-x*s)*(π a*signedBit (R a z.2)) := by dsimp [mixedMass,markSign,s];ring
  have right (v : Y) : mixedMass x y π ν (.inr v)*markSign R z (.inr v)=y*(ν v*signedBit (R z.1 v)) := by dsimp [mixedMass,markSign];ring
  simp_rw [left,right];rw [←mul_sum,←mul_sum];dsimp [s,average];ring

theorem marked_bias_bound (R : X→Y→Bool) (π : V X) (ν d : V Y) (prob : capacities π) (law : capacities d)
    {x y : ℝ} (xp : 0≤x) (yp : 0≤y) :
    average (productLaw π d) (fun z=>|average (mixedMass x y π ν) (markSign R z)|)≤
      y*average π (fun b=>|average ν (fun i=>signedBit (R b i))|)+x*average d (fun u=>|average π (fun a=>signedBit (R a u))|) := by
  let m b := average ν (fun i=>signedBit (R b i))
  let h u := average π (fun a=>signedBit (R a u))
  have one (z : X×Y) : |average (mixedMass x y π ν) (markSign R z)|≤y* |m z.1| +x* |h z.2| := by
    rw [marked_imbalance]
    have triangle := abs_sub (y*m z.1) (x*signedBit (R z.1 z.2)*h z.2)
    have unit : |signedBit (R z.1 z.2)|=1 := by cases e : R z.1 z.2 <;> norm_num [signedBit,bit,e]
    simpa only [abs_mul,abs_of_nonneg xp,abs_of_nonneg yp,unit,mul_one] using triangle
  have q := product_probability prob law
  have bound := sum_le_sum (s:=univ) (fun z _=>mul_le_mul_of_nonneg_left (one z) (q.1 z))
  change _≤average (productLaw π d) (fun z=>y* |m z.1| +x* |h z.2|) at bound
  rw [product_average] at bound
  have inner (b : X) : average d (fun u=>y* |m b| +x* |h u|)=y* |m b| +x*average d (fun u=>|h u|) := by
    change average d ((fun _=>y* |m b|)+(fun u=>x* |h u|))=_
    rw [map_add,avg_constant d law,avg_scale]
  change _≤average π (fun b=>average d (fun u=>y* |m b| +x* |h u|)) at bound
  simp_rw [inner] at bound
  change _≤average π ((fun b=>y* |m b|)+(fun _=>x*average d (fun u=>|h u|))) at bound
  rw [map_add,avg_scale,avg_constant π prob] at bound;exact bound

omit [Fintype X] [Fintype Y] in theorem block_symmetry (P : M X) (Q : M Y) (R : X→Y→ℝ) (p : symm P) (q : symm Q) : symm (blockGraph P Q R) := by
  intro i j;cases i <;> cases j <;> first | exact p _ _ | exact q _ _ | rfl
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.true_mark
#print axioms SparseHalfSuite.Cuts.marked_imbalance
#print axioms SparseHalfSuite.Cuts.marked_bias_bound
#print axioms SparseHalfSuite.Cuts.block_symmetry
