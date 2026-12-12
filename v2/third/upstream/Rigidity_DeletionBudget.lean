import Rigidity_Deletion
import Rigidity_CoreLabels
open Finset R3Spectral
namespace SparseHalfSuite.Deletion
open Cuts Minimum PathStructure DegreeReduction
noncomputable section

theorem exterior_payment {h m H p e : ℝ} (h0 : 0≤h) (small : h≤2/25)
    (m0 : 0≤m) (mh : m≤h) (holesBound : H≤49/5000)
    (price : 5*p^2≤16*h*m*H) (mantel : 4*e≤h^2)
    (large : h/2≤m → e≤m*(h-m)) : p+2*e<3/200 := by
  let u := m/h
  have u0 : 0≤u := div_nonneg m0 h0
  have u1 : u≤1 := by
    rcases h0.eq_or_lt with z|pos
    · simp [u,z.symm]
    · exact (div_le_one pos).mpr mh
  have tie : u*h=m := by
    rcases h0.eq_or_lt with z|pos
    · have mz : m=0 := le_antisymm (mh.trans_eq z.symm) m0
      simp [z.symm,mz]
    · exact div_mul_cancel₀ _ pos.ne'
  have sq : h^2≤(2/25)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr small) (show 0≤2/25+h by linarith)]
  have scale := mul_le_mul_of_nonneg_left holesBound (show 0≤16*h*m by positivity)
  have reduced : 5*p^2≤(16*(49/5000))*((2/25)^2*u) := by
    nlinarith only [price,scale,show h*m=h^2*u by rw [←tie];ring,mul_le_mul_of_nonneg_right sq u0]
  have pay : p≤Real.sqrt u/70 := by
    by_contra! contra
    have product := mul_pos (sub_pos.mpr contra) (show 0<p+Real.sqrt u/70 by linarith [Real.sqrt_nonneg u])
    nlinarith only [product,reduced,Real.sq_sqrt u0,u0]
  by_cases low : u≤1/2
  · have bound := small_overlap u0 low h0 small
    linarith only [bound,pay,mantel]
  · have a := mul_le_mul_of_nonneg_right (le_of_not_ge low) h0
    have caps := large (by linarith only [a,tie])
    have prod := mul_nonneg u0 (sub_nonneg.mpr u1)
    have unit : m*(h-m)=h^2*(u*(1-u)) := by rw [←tie];ring
    have chain := mul_le_mul_of_nonneg_right sq prod
    nlinarith only [caps,pay,overlap u0,unit,chain]

variable {I : Type} [Fintype I] [DecidableEq I]

theorem repair_with_holes (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E)
    (ir : Irreflexive E) (tf : TriangleFree E) (input : DiscreteCompletion) {w : V I}
    (hw : capacities w) (s : Finset I) (c : I→Fin 5)
    (edges : ∀ i∈s,∀ j∈s,E i j → c j=c i+1 ∨ c j=c i+4)
    (remove : (∑ i,shore w sᶜ i)≤2/25)
    (holesBound : missingCycle (matrixOf E) (fiber w s c)≤49/5000) :
    beta (matrixOf E) w<23/1000 := by
  let A := matrixOf E
  let a := fiber w s c
  let b := shore w sᶜ
  have mtf := matrix_triangle E sy ir tf
  have a0 k i : 0≤a k i := by
    dsimp [a,fiber];split <;> simp [hw.1 i]
  have b0 i : 0≤b i := by by_cases h : i∈s <;> simp [b,shore,h,hw.1 i]
  have bh : 0≤∑ i,b i := sum_nonneg (fun i _=>b0 i)
  obtain ⟨m,m0,mh,degree,large⟩ := independent_exterior E sy ir tf b b0
  obtain ⟨k,l,nd,price⟩ := label_budget A mtf a b a0 b0 degree
  let p := ∑ v,b v*(labelPrice (fun j=>row A (a j) v) (k v)+labelPrice (fun j=>row A (a j) v) (l v))
  change 5*p^2≤_ at price
  have budget := exterior_payment bh remove m0 mh holesBound price (mantel_weighted A mtf b b0) large
  obtain ⟨S,twice,description⟩ := labelled_profiles w s c k l nd
  have cost := label_cost A mtf a b k l nd b0 (core_free E w s c edges)
  have same : (∑ j,energy A (shore w (S j)))≤p+2*energy A b := by
    simp_rw [description];exact cost
  have small : (∑ j,energy A (shore w (S j)))<3/200 := same.trans_lt budget
  have half := five_shores E sy ir tf input hw S twice (small.le.trans (by norm_num))
  change beta A w≤1/50+(∑ j,energy A (shore w (S j)))/5 at half
  change beta A w<_
  linarith
end
end SparseHalfSuite.Deletion
#print axioms SparseHalfSuite.Deletion.exterior_payment
#print axioms SparseHalfSuite.Deletion.repair_with_holes
