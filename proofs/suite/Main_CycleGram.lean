import Main_CycleLower
import Main_SphericalHalf
import Main_RationalArc
import R4_BipartiteGram
open Finset R3Spectral
namespace SparseHalfSuite.Cycle
open Regular
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem edge_sum (p : Equiv.Perm I) (B : M I) (sym : symm B) :
    (∑ i,∑ j,adjacency p i j*B i j)/2=∑ i,B i (p i) := by
  have line i : (∑ j,adjacency p i j*B i j)=B i (p i)+B i (p.symm i) := by
    have eq (j : I) : i=p j ↔ j=p.symm i :=
      ⟨fun h=>p.injective (h.symm.trans (p.apply_symm_apply _).symm),fun h=>h ▸ (p.apply_symm_apply _).symm⟩
    simp [adjacency,add_mul,ite_mul,sum_add_distrib,eq]
  have rev := Equiv.sum_comp p (fun i=>B i (p.symm i))
  have flip : (∑ i,B i (p.symm i))=∑ i,B i (p i) := by
    rw [←rev];simp only [Equiv.symm_apply_apply];exact sum_congr rfl (fun i _=>sym _ _)
  simp [line,sum_add_distrib,flip]

theorem cycle_gram (p : Equiv.Perm I) (w : V I) {X : M I} (sym : symm X) :
    gramCost (adjacency p) w X=∑ i,(w i*w (p i))*(1+X i (p i)) := by
  let B i j := w i*w j*(1+X i j)
  have sy : symm B := by intro i j;dsimp [B];rw [sym i j,mul_comm (w i)]
  rw [←edge_sum p B sy]
  unfold gramCost dotCost form row
  congr 1
  simp only [mul_sum,←sum_add_distrib]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _;dsimp [B];ring

theorem cycle_cap_sharp (k : ℕ) (hk : 0<k) :
    let I := Fin (2*k+1)
    let p := finRotate (2*k+1)
    R4Sphere.sphereValue (adjacency p) (uniform I) ≤ 4/((k:ℝ)*(2*(k:ℝ)+1)^2) := by
  let n := 2*k+1
  let I := Fin n
  let p := finRotate n
  let u (i : I) := oriented k i.val
  let X := R4Bip.gram3 (fun i=>(u i).1) (fun i=>(u i).2) (fun _=>0)
  have corrX : X∈corr := by
    apply R4Bip.gram3corr
    intro i;simpa [pow_two,u,inner2] using semi_unit hk i.val
  have steps (i : I) : 1+X i (p i)≤2/(k:ℝ)^2 := by
    change 1+((u i).1*(u (p i)).1+(u i).2*(u (p i)).2+0*0)≤_
    simp only [mul_zero,add_zero]
    change 1+inner2 (oriented k i.val) (oriented k (p i).val)≤_
    have next : (p i).val=if i=Fin.last (2*k) then 0 else i.val+1 := coe_finRotate i
    by_cases last : i=Fin.last (2*k)
    · rw [next,if_pos last,show i.val=2*k from congrArg Fin.val last,closing hk];positivity
    · rw [next,if_neg last]
      apply signed_gap hk
      have := Fin.val_lt_last last
      exact this
  obtain ⟨Y,yc,ym⟩ := minimum_exists (adjacency p) (uniform I)
  have pay : R4Sphere.sphereValue (adjacency p) (uniform I)≤gramCost (adjacency p) (uniform I) X :=
    (R4Sphere.valueAtMin _ _ yc ym).trans_le (ym corrX)
  change R4Sphere.sphereValue (adjacency p) (uniform I)≤_
  apply pay.trans
  rw [cycle_gram p _ corrX.1]
  have norm : ∀ i : I,uniform I i=1/(2*(k:ℝ)+1) := by intro i;simp [uniform,orderR,I,n]
  have last : 1+X (Fin.last (2*k)) (p (Fin.last (2*k)))=0 := by
    change 1+((u _).1*(u _).1+(u _).2*(u _).2+0*0)=_
    simp only [u,mul_zero,add_zero]
    change 1+inner2 (oriented k (2*k)) (oriented k (p (Fin.last (2*k))).val)=0
    rw [show (p (Fin.last (2*k))).val=0 by simp [p,n],closing hk]
  have tot := sum_le_sum (s:=univ) (fun i _=>steps (Fin.castSucc i))
  have bound : (∑ i : I,(1+X i (p i)))≤(2*(k:ℝ))*(2/(k:ℝ)^2) := by
    rw [Fin.sum_univ_castSucc,last,add_zero]
    simpa using tot
  simp only [norm,←mul_sum]
  have pos : 0<2*(k:ℝ)+1 := by positivity
  calc
    _ ≤ (1/(2*(k:ℝ)+1)*(1/(2*(k:ℝ)+1)))*((2*(k:ℝ))*(2/(k:ℝ)^2)) :=
      mul_le_mul_of_nonneg_left bound (by positivity)
    _ = _ := by field_simp [show (k:ℝ)≠0 by positivity];ring

theorem cycle_cap (k : ℕ) (hk : 0<k) :
    let I := Fin (2*k+1)
    let p := finRotate (2*k+1)
    R4Sphere.sphereValue (adjacency p) (uniform I) ≤ 2/((2*(k:ℝ)+1)*(k:ℝ)^2) := by
  apply (cycle_cap_sharp k hk).trans
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [sq_nonneg (k:ℝ),show 0≤(k:ℝ) by positivity]

end
end SparseHalfSuite.Cycle
#print axioms SparseHalfSuite.Cycle.edge_sum
#print axioms SparseHalfSuite.Cycle.cycle_gram
#print axioms SparseHalfSuite.Cycle.cycle_cap_sharp
#print axioms SparseHalfSuite.Cycle.cycle_cap
