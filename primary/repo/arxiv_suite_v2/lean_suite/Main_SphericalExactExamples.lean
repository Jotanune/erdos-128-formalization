import Main_SphericalExactRegular
import Main_SphericalExactHundred
open Finset R3Spectral
namespace SparseHalfSuite.SphericalExact
open Regular FiniteCheck SpectralReplay
noncomputable section

theorem of_table (g : Graph) (n : ℕ) [NeZero n] (side : ℕ) (d t r b : ℤ)
    (d0 : 0≤d) (tpos : 0<t) (bd : 0≤b) (scale : 0<(n:ℤ)^2*(r+t))
    (certificate : Equalities g n side d t r b) :
    let A:=realMatrix (adj g (n:=n))
    beta A (uniform (Fin n))=((d:ℝ)-t)/(8*n) ∧ R4Sphere.sphereValue A (uniform (Fin n))=((d:ℝ)-t)/(2*n) := by
  let a:=adj g (n:=n)
  let A:=realMatrix a
  let K:=centered g n d t
  let D:ℤ:=(n:ℤ)^2*(r+t)
  let z:=signed side (n:=n)
  obtain ⟨sym,degree,ev,gram⟩:=certificate
  have E (i j : Fin n) : ((value g i j:ℤ):ℝ)=A i j :=
    cast_entry a i j
  have G i j : D*(intRow a i j+if i=j then t else 0)=(∑ l,K l i*K l j)+b := by
    change D*(value g i j+if i=j then t else 0)=_
    by_cases h : i=j <;> simpa [D,K,delta,h] using gram i j
  have ps:=gram_shift a K t D b scale bd G
  have realG i j : (D:ℝ)*(A i j+if i=j then (t:ℝ) else 0)=(∑ l,(K l i:ℝ)*(K l j:ℝ))+(b:ℝ) := by
    have e:=congrArg (fun q:ℤ=>(q:ℝ)) (G i j)
    push_cast at e
    simpa [A,cast_entry] using e
  have reg (i : Fin n) : row A (fun _=>1) i=(d:ℝ) := by
    have e:=congrArg (fun q:ℤ=>(q:ℝ)) (degree i)
    push_cast at e;simpa only [row,mul_one,E] using e
  have signs (i : Fin n) : (z i:ℝ)=1 ∨ (z i:ℝ)= -1 := by
    by_cases e:side.testBit i=true <;> simp [z,signed,e]
  have eigen i : row A (fun j=>(z j:ℝ)) i= -(t:ℝ)*(z i:ℝ) := by
    have e:=real_row_of_int a z (-t) (show ∀ i,(∑ j,intRow a i j*z j)= -t*z i from ev) i
    simpa using e
  have sy : symm A := by intro i j;simp [A,a,realMatrix,sym i j]
  have paid:=regular_values sy (by exact_mod_cast d0) (by exact_mod_cast tpos) reg ps (fun i=>(z i:ℝ)) signs eigen
      (fun l i=>(K l i:ℝ)) (by exact_mod_cast scale : (0:ℝ)<D) (by exact_mod_cast bd : (0:ℝ)≤b) realG
  simpa only [orderR,Fintype.card_fin] using paid

theorem clebsch_exact :
    let A:=realMatrix (adj R2Controls.g0 (n:=16))
    beta A (uniform (Fin 16))=1/64 ∧ R4Sphere.sphereValue A (uniform (Fin 16))=1/16 := by
  obtain ⟨physical,sphere⟩:=of_table R2Controls.g0 16 26985 5 3 1 512 (by decide) (by decide) (by decide) (by decide) clebsch_table
  exact ⟨physical.trans (by norm_num),sphere.trans (by norm_num)⟩

theorem higman_sims_exact :
    let A:=realMatrix (adj R2Controls.g1 (n:=100))
    beta A (uniform (Fin 100))=7/400 ∧ R4Sphere.sphereValue A (uniform (Fin 100))=7/100 := by
  obtain ⟨physical,sphere⟩:=of_table R2Controls.g1 100 1143473279611443785385939486454 22 8 2 30000 (by decide) (by decide) (by decide) (by decide) higman_sims_table
  exact ⟨physical.trans (by norm_num),sphere.trans (by norm_num)⟩

end
end SparseHalfSuite.SphericalExact
#print axioms SparseHalfSuite.SphericalExact.of_table
#print axioms SparseHalfSuite.SphericalExact.clebsch_exact
#print axioms SparseHalfSuite.SphericalExact.higman_sims_exact
