import Cayley_QuadraticField
import Cayley_OctagonShore
open Finset R3Spectral
namespace SparseHalfSuite.Octagon
open QuadraticField Regular
noncomputable section

theorem conjugate_vertex (i : Fin 8) :
    Related (vertex i).re ((vertex i)^3).re ∧ Related (vertex i).im (-((vertex i)^3).im) := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have cu : (Real.sqrt 2)^3=2*Real.sqrt 2 := by rw [pow_succ,sq]
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases cases with h|h|h|h|h|h|h|h <;> subst i
  · refine ⟨⟨2,by decide,2,0,?_,?_⟩,⟨2,by decide,0,0,?_,?_⟩⟩
    all_goals norm_num [vertex,pow_succ,Complex.mul_re,Complex.mul_im]
  · refine ⟨⟨2,by decide,0,1,?_,?_⟩,⟨2,by decide,0,1,?_,?_⟩⟩
    all_goals norm_num [vertex,pow_succ,Complex.mul_re,Complex.mul_im]
    all_goals nlinarith only [sq,cu]
  · refine ⟨⟨2,by decide,0,0,?_,?_⟩,⟨2,by decide,2,0,?_,?_⟩⟩
    all_goals norm_num [vertex,pow_succ,Complex.mul_re,Complex.mul_im]
  · refine ⟨⟨2,by decide,0,-1,?_,?_⟩,⟨2,by decide,0,1,?_,?_⟩⟩
    all_goals norm_num [vertex,pow_succ,Complex.mul_re,Complex.mul_im]
    all_goals nlinarith only [sq,cu]
  · refine ⟨⟨2,by decide,-2,0,?_,?_⟩,⟨2,by decide,0,0,?_,?_⟩⟩
    all_goals norm_num [vertex,pow_succ,Complex.mul_re,Complex.mul_im]
  · refine ⟨⟨2,by decide,0,-1,?_,?_⟩,⟨2,by decide,0,-1,?_,?_⟩⟩
    all_goals norm_num [vertex,pow_succ,Complex.mul_re,Complex.mul_im]
    all_goals nlinarith only [sq,cu]
  · refine ⟨⟨2,by decide,0,0,?_,?_⟩,⟨2,by decide,-2,0,?_,?_⟩⟩
    all_goals norm_num [vertex,pow_succ,Complex.mul_re,Complex.mul_im]
  · refine ⟨⟨2,by decide,0,1,?_,?_⟩,⟨2,by decide,0,-1,?_,?_⟩⟩
    all_goals norm_num [vertex,pow_succ,Complex.mul_re,Complex.mul_im]
    all_goals nlinarith only [sq,cu]

theorem eigen_conjugate {I : Type} (N : I→Finset I) (θ : I→Fin 8) (a b : ℤ)
    (mode : ∀ i,(∑ j∈N i,vertex (θ j))=(((a:ℝ)-b*Real.sqrt 2:ℝ):ℂ)*vertex (θ i)) (i : I) :
    (∑ j∈N i,(vertex (θ j))^3)=(((a:ℝ)+b*Real.sqrt 2:ℝ):ℂ)*(vertex (θ i))^3 := by
  let L : ℝ := a-b*Real.sqrt 2
  let H : ℝ := a+b*Real.sqrt 2
  have pair : Related L H := ⟨1,by decide,a,-b,by dsimp [L];push_cast;ring,by dsimp [H];push_cast;ring⟩
  have re := congrArg Complex.re (mode i)
  have im := congrArg Complex.im (mode i)
  simp only [Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero] at re im
  have R := summed (N i) _ _ (fun j _=>(conjugate_vertex (θ j)).1)
  have T := summed (N i) _ _ (fun j _=>(conjugate_vertex (θ j)).2)
  rw [re] at R
  rw [im] at T
  have r := unique R (times pair (conjugate_vertex (θ i)).1)
  have t := unique T (times pair (conjugate_vertex (θ i)).2)
  rw [Finset.sum_neg_distrib] at t
  apply Complex.ext
  · simpa [H,Complex.mul_re] using r
  · simp [Complex.mul_im];change (∑ j∈N i,((vertex (θ j))^3).im)=H*((vertex (θ i))^3).im
    linarith only [t]

theorem octagonal_shores {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] (A : M I) (sy : symm A)
    (N : I→Finset I) (d : ℝ) (rows : ∀ z : V I,∀ i,row A z i=∑ j∈N i,z j)
    (reg : ∀ i,row A (fun _=>1) i=d) (θ : I→Fin 8) (m : ℕ)
    (same : ∀ t,(univ.filter (fun i=>θ i=t)).card=m) (a b : ℤ)
    (mode : ∀ i,(∑ j∈N i,vertex (θ j))=(((a:ℝ)-b*Real.sqrt 2:ℝ):ℂ)*vertex (θ i)) :
    ∃ z : V I,(∀ i,z i=1 ∨ z i= -1) ∧ (∑ i,z i)=0 ∧
      ∀ ε : ℝ,ε=1 ∨ ε= -1 →
        (fun i=>(1+ε*z i)/(2*orderR I))∈halves (uniform I) ∧
        energy A (fun i=>(1+ε*z i)/(2*orderR I))=(d+a-b)/(8*orderR I) :=
  shore_cost A sy N d rows reg θ m same a b mode (eigen_conjugate N θ a b mode)
end
end SparseHalfSuite.Octagon
#print axioms SparseHalfSuite.Octagon.conjugate_vertex
#print axioms SparseHalfSuite.Octagon.eigen_conjugate
#print axioms SparseHalfSuite.Octagon.octagonal_shores
