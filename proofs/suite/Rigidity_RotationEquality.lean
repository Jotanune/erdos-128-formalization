import Rigidity_RotationLoss
import Rigidity_ModelChoice
open Finset R3Spectral
namespace SparseHalfSuite.Deletion
noncomputable section
variable {I : Type} [Fintype I]

theorem vanishing_rotations (m : Fin 5→ℝ) {M : ℝ} (M0 : 0≤M)
    (bound : 1/50≤1/50-(∑ i,(m i+m (i+3)-2/5)^2)/10-
      (7/16-13/70*(2+(17/29)^2))*M/5) : M=0 ∧ ∀ i,m i=1/5 := by
  let D := ∑ i,(m i+m (i+3)-2/5)^2
  have D0 : 0≤D := sum_nonneg fun i _=>sq_nonneg _
  change 1/50≤1/50-D/10-_*M/5 at bound
  have E := mul_nonneg bracket.le M0
  have m0 : M=0 := by
    by_contra n
    have := mul_pos bracket (lt_of_le_of_ne M0 (Ne.symm n));linarith
  have zero : D=0 := by linarith
  have each i : m i+m (i+3)=2/5 := by
    have le := single_le_sum (s:=univ) (fun j _=>sq_nonneg (m j+m (j+3)-2/5)) (mem_univ i)
    change _≤D at le
    nlinarith only [le,zero,sq_nonneg (m i+m (i+3)-2/5)]
  have a : m 0+m 3=2/5 := each 0
  have b : m 1+m 4=2/5 := each 1
  have c : m 2+m 0=2/5 := each 2
  have d : m 3+m 1=2/5 := each 3
  have e : m 4+m 2=2/5 := each 4
  refine ⟨m0,fun i=>?_⟩
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases cases with h|h|h|h|h <;> rw [h] <;> linarith only [a,b,c,d,e]

theorem equality_budget (A : M I) (tf : R4Sphere.TF A) {w : V I} (hw : capacities w) (c : I→Fin 5)
    (r : Fin 5→ℝ) (lo : ∀ j,7/16≤r j) (hi : ∀ j,r j≤17/29)
    (q : ∀ j,r j*push c w (j+1)=1/2-push c w j-push c w (j+3))
    (loss : energy (added A c) w≤13/70*energy (absent A c) w) (bad : 1/50≤beta A w) :
    beta A w=1/50 ∧ energy (absent A c) w=0 ∧ energy (added A c) w=0 ∧ ∀ j,push c w j=1/5 := by
  let m := push c w
  let M := energy (absent A c) w
  let η := energy (added A c) w
  let Vv := ∑ j,(m j+m (j+3)-2/5)^2
  have Kn := (defect_properties A tf c).2.2.1
  have Bn := (defect_properties A tf c).2.2.2
  have M0 : 0≤M := div_nonneg (nonnegative_form _ Kn w w hw.1 hw.1) (by norm_num)
  have η0 : 0≤η := div_nonneg (nonnegative_form _ (fun i j=>(Bn i j).1) w w hw.1 hw.1) (by norm_num)
  have valid j := lifted_rotation w hw c r j (by linarith only [lo j]) (by linarith only [hi j]) (q j)
  let f j v := w v*occupation r j (c v)
  have each j : beta A w≤energy A (f j) := beta_le hw (valid j).1
  have all := sum_le_sum (s:=univ) (fun j _=>each j)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at all
  have ideal j : energy (fun u v=>modelKernel (c u) (c v)) (f j)=forward m j := (valid j).2
  have charge := rotation_loss A tf w hw.1 c r lo hi
  change (∑ j,energy A (f j))≤(∑ j,energy _ (f j))-7/16*M+(2+(17/29)^2)*η at charge
  simp_rw [ideal] at charge
  have mean := model_rotation_mean m ((push_mass c w).trans hw.2)
  change (∑ i,forward m i)/5=1/50-Vv/10 at mean
  have inequality : beta A w≤1/50-Vv/10-(7/16-13/70*(2+(17/29)^2))*M/5 := by
    change η≤13/70*M at loss
    norm_num at all;linarith only [charge,mean,all,loss]
  obtain ⟨mz,uniform⟩ := vanishing_rotations m M0 (bad.trans inequality)
  have ηz : η=0 := le_antisymm (by change η≤13/70*M at loss;rw [mz] at loss;linarith) η0
  have V0 : 0≤Vv := sum_nonneg fun i _=>sq_nonneg _
  rw [mz] at inequality
  exact ⟨le_antisymm (by linarith) bad,mz,ηz,uniform⟩

theorem positive_entry {K : M I} (non : ∀ i j,0≤K i j) {w : V I} (hw : ∀ i,0≤w i)
    (zero : energy K w=0) (u v : I) (wu : 0<w u) (wv : 0<w v) : K u v=0 := by
  classical
  have nn i j := mul_nonneg (mul_nonneg (hw i) (hw j)) (non i j)
  have first := single_le_sum (s:=univ) (fun j _=>nn u j) (mem_univ v)
  have sec := single_le_sum (s:=univ) (fun i _=>sum_nonneg (s:=univ) fun j _=>nn i j) (mem_univ u)
  have all := energy_pairs K w
  by_contra n
  have strict := mul_pos (mul_pos wu wv) (lt_of_le_of_ne (non u v) (Ne.symm n))
  linarith only [first,sec,all,zero,strict]

end
end SparseHalfSuite.Deletion
#print axioms SparseHalfSuite.Deletion.vanishing_rotations
#print axioms SparseHalfSuite.Deletion.equality_budget
#print axioms SparseHalfSuite.Deletion.positive_entry
