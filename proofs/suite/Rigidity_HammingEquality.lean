import Rigidity_HammingBound
open Finset
namespace SparseHalfSuite.CubePurchase
noncomputable section

theorem charges (a : Fin 8→ℝ) : (∑ i,a i*(2*a i+near a i))=2*Cube.bill a := by
  have expand (f : Fin 8→ℝ) : (∑ i,f i)=f 0+(f 1+(f 2+(f 3+(f 4+(f 5+(f 6+f 7)))))) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  unfold near; simp only [expand]
  simp only [show distance 0 0=0 by decide,show distance 0 1=1 by decide,show distance 0 2=1 by decide,show distance 0 3=2 by decide,show distance 0 4=1 by decide,show distance 0 5=2 by decide,show distance 0 6=2 by decide,show distance 0 7=3 by decide,
    show distance 1 0=1 by decide,show distance 1 1=0 by decide,show distance 1 2=2 by decide,show distance 1 3=1 by decide,show distance 1 4=2 by decide,show distance 1 5=1 by decide,show distance 1 6=3 by decide,show distance 1 7=2 by decide,
    show distance 2 0=1 by decide,show distance 2 1=2 by decide,show distance 2 2=0 by decide,show distance 2 3=1 by decide,show distance 2 4=2 by decide,show distance 2 5=3 by decide,show distance 2 6=1 by decide,show distance 2 7=2 by decide,
    show distance 3 0=2 by decide,show distance 3 1=1 by decide,show distance 3 2=1 by decide,show distance 3 3=0 by decide,show distance 3 4=3 by decide,show distance 3 5=2 by decide,show distance 3 6=2 by decide,show distance 3 7=1 by decide,
    show distance 4 0=1 by decide,show distance 4 1=2 by decide,show distance 4 2=2 by decide,show distance 4 3=3 by decide,show distance 4 4=0 by decide,show distance 4 5=1 by decide,show distance 4 6=1 by decide,show distance 4 7=2 by decide,
    show distance 5 0=2 by decide,show distance 5 1=1 by decide,show distance 5 2=3 by decide,show distance 5 3=2 by decide,show distance 5 4=1 by decide,show distance 5 5=0 by decide,show distance 5 6=2 by decide,show distance 5 7=1 by decide,
    show distance 6 0=2 by decide,show distance 6 1=3 by decide,show distance 6 2=1 by decide,show distance 6 3=2 by decide,show distance 6 4=1 by decide,show distance 6 5=2 by decide,show distance 6 6=0 by decide,show distance 6 7=1 by decide,
    show distance 7 0=3 by decide,show distance 7 1=2 by decide,show distance 7 2=2 by decide,show distance 7 3=1 by decide,show distance 7 4=2 by decide,show distance 7 5=1 by decide,show distance 7 6=1 by decide,show distance 7 7=0 by decide]
  norm_num [Cube.bill];ring

theorem parity_rigidity {a : Fin 8→ℝ} (pos : ∀ i,0≤a i) (cap : ∀ i,a i≤1/10)
    (total : ∑ i,a i=2/5) (bills : ∀ i,0<a i → Bills a i)
    (hx : Cube.bitX a=0) (hy : Cube.bitY a=0) (hz : Cube.bitZ a=0) :
    let p (i : Fin 8) := (5/2:ℝ)*a i
    Cube.bill a=1/25 ∧
    ((Cube.parity p=1 ∧ a 0=1/10 ∧ a 3=1/10 ∧ a 5=1/10 ∧ a 6=1/10 ∧
      a 1=0 ∧ a 2=0 ∧ a 4=0 ∧ a 7=0) ∨
     (Cube.parity p= -1 ∧ a 0=0 ∧ a 3=0 ∧ a 5=0 ∧ a 6=0 ∧
      a 1=1/10 ∧ a 2=1/10 ∧ a 4=1/10 ∧ a 7=1/10)) := by
  let p (i : Fin 8) := (5/2:ℝ)*a i
  have weighted i : a i*(2*a i+near a i)≤a i*(1/5) := by
    rcases (pos i).eq_or_lt with z|positive
    · simp [←z]
    · exact mul_le_mul_of_nonneg_left (hamming_bound pos cap total i positive (bills i positive)) positive.le
  have upper := sum_le_sum (s:=univ) (fun i _=>weighted i)
  rw [charges,←sum_mul,total] at upper
  have scale : Cube.bill p=25/4*Cube.bill a := by unfold Cube.bill p;ring
  have m : Cube.total p=1 := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at total
    change a 0+(a 1+(a 2+(a 3+(a 4+(a 5+(a 6+a 7))))))=2/5 at total
    unfold Cube.total p;linarith
  have x : Cube.bitX p=0 := by unfold Cube.bitX p at *;linarith
  have y : Cube.bitY p=0 := by unfold Cube.bitY p at *;linarith
  have z : Cube.bitZ p=0 := by unfold Cube.bitZ p at *;linarith
  have walsh := Cube.cube_equality (fun i=>mul_nonneg (by norm_num : (0:ℝ)≤5/2) (pos i)) m x y z
  have eq : Cube.bill p=1/4 := by linarith [walsh.1]
  obtain ⟨alt,xy,xz,yz⟩ := walsh.2.mp eq
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7⟩ := Cube.invert_at_equality m x y z xy xz yz
  change Cube.bill a=1/25 ∧ _
  refine ⟨by linarith,?_⟩
  rcases alt with plus|minus
  · left;refine ⟨plus,?_⟩
    rw [plus] at p0 p1 p2 p3 p4 p5 p6 p7
    dsimp [p] at p0 p1 p2 p3 p4 p5 p6 p7
    exact ⟨by linarith only [p0],by linarith only [p3],by linarith only [p5],by linarith only [p6],by linarith only [p1],by linarith only [p2],by linarith only [p4],by linarith only [p7]⟩
  · right;refine ⟨minus,?_⟩
    rw [minus] at p0 p1 p2 p3 p4 p5 p6 p7
    dsimp [p] at p0 p1 p2 p3 p4 p5 p6 p7
    exact ⟨by linarith only [p0],by linarith only [p3],by linarith only [p5],by linarith only [p6],by linarith only [p1],by linarith only [p2],by linarith only [p4],by linarith only [p7]⟩
end
end SparseHalfSuite.CubePurchase
#print axioms SparseHalfSuite.CubePurchase.charges
#print axioms SparseHalfSuite.CubePurchase.parity_rigidity
