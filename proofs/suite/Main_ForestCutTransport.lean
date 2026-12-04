import Main_ForestBlockLaw
import Main_RegionalSections
import Inertia_ArcEmbedding
import Rigidity_ParityModel
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open PentagonGluing FiniteRows Minimum
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [DecidableEq J] in
theorem relabel_energy (e : J≃I) (A : M I) (f : V I) :
    energy (fun j k=>A (e j) (e k)) (f ∘ e)=energy A f := by
  rw [←push_energy e A,show push e (f ∘ e)=f from push_reindex e f]

omit [DecidableEq J] in
theorem relabel_beta (e : J≃I) (A : M I) {w : V I} (hw : capacities w) :
    beta (fun j k=>A (e j) (e k)) (w ∘ e)=beta A w := by
  have law : capacities (w ∘ e) := ⟨fun j=>hw.1 (e j),(e.sum_comp w).trans hw.2⟩
  rw [ParityModel.complete_pullback e A law,show push e (w ∘ e)=w from push_reindex e w]

theorem relabel_cut (e : J≃I) (A : M I) (w : V I) (U : Finset J) :
    insideCost (fun j k=>A (e j) (e k)) (w ∘ e) U=insideCost A w (U.map e.toEmbedding) := by
  let V := U.map e.toEmbedding
  have mem j : e j∈V ↔ j∈U := by simp [V]
  have first : shore (w ∘ e) U=shore w V ∘ e := by funext j;simp [shore,mem]
  have second : shore (w ∘ e) Uᶜ=shore w Vᶜ ∘ e := by funext j;simp [shore,mem]
  unfold insideCost;rw [first,second,relabel_energy,relabel_energy]

variable {E : I→I→Prop} [DecidableRel E]

omit [Fintype I] in
theorem cut_block_matrix (S : Finset I) (sy : Symmetric E) :
    let U := {i : I // i∈S}
    let V := {i : I // i∉S}
    let P (i j : U) := decide (E i.val j.val)
    let Q (i j : V) := decide (E i.val j.val)
    let R (i : U) (j : V) := decide (E i.val j.val)
    let e := Equiv.sumCompl (fun i=>i∈S)
    blockGraph (fun i j=>bit (P i j)) (fun i j=>bit (Q i j)) (fun i j=>bit (R i j))=
       fun i j=>matrixOf E (e i) (e j) := by
  intro U V P Q R e
  have edge (u v : I) : bit (decide (E u v))=matrixOf E u v := by simp [bit,matrixOf]
  funext i j;cases i with
  | inl i => cases j with
    | inl j => exact edge i.val j.val
    | inr j => exact edge i.val j.val
  | inr i => cases j with
    | inr j => exact edge i.val j.val
    | inl j =>
      change bit (decide (E j.val i.val))=matrixOf E i.val j.val
      rw [edge];unfold matrixOf
      by_cases h : E j.val i.val
      · simp [h,sy h]
      · simp [h,show ¬E i.val j.val from fun hh=>h (sy hh)]

theorem cut_block_weights (w : V I) (hw : capacities w) (S : Finset I) {x y : ℝ} (xp : 0<x) (yp : 0<y)
    (mx : ∑ i,shore w S i=x) (my : ∑ i,shore w Sᶜ i=y) :
    let U := {i : I // i∈S}
    let V := {i : I // i∉S}
    let π (i : U) := w i.val/x
    let ν (j : V) := w j.val/y
    let e := Equiv.sumCompl (fun i=>i∈S)
    capacities π ∧ capacities ν ∧ mixedMass x y π ν=w ∘ e := by
  intro U V π ν e
  have left := e.sum_comp (shore w S)
  have right := e.sum_comp (shore w Sᶜ)
  simp only [Fintype.sum_sum_type,Equiv.sumCompl_apply_inl,Equiv.sumCompl_apply_inr,e] at left right
  have la (i : U) : shore w S i.val=w i.val := if_pos i.property
  have lb (i : V) : shore w S i.val=0 := if_neg i.property
  have ra (i : U) : shore w Sᶜ i.val=0 := if_neg (by simp [i.property])
  have rb (i : V) : shore w Sᶜ i.val=w i.val := if_pos (by simp [i.property])
  have ma : (∑ i : U,w i.val)=x := by
    simpa only [la,lb,sum_const_zero,add_zero] using left.trans mx
  have mb : (∑ i : V,w i.val)=y := by
    simpa only [ra,rb,sum_const_zero,zero_add] using right.trans my
  refine ⟨⟨fun i=>div_nonneg (hw.1 i.val) xp.le,?_⟩,⟨fun j=>div_nonneg (hw.1 j.val) yp.le,?_⟩,?_⟩
  · simp only [π,div_eq_mul_inv,←sum_mul,ma,mul_inv_cancel₀ xp.ne']
  · simp only [ν,div_eq_mul_inv,←sum_mul,mb,mul_inv_cancel₀ yp.ne']
  · funext i;cases i with
    | inl i => change x*(w i.val/x)=w i.val;field_simp
    | inr j => change y*(w j.val/y)=w j.val;field_simp
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.relabel_energy
#print axioms SparseHalfSuite.Cuts.relabel_beta
#print axioms SparseHalfSuite.Cuts.relabel_cut
#print axioms SparseHalfSuite.Cuts.cut_block_matrix
#print axioms SparseHalfSuite.Cuts.cut_block_weights
