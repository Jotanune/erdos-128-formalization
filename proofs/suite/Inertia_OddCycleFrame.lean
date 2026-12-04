import Inertia_BaseFrame
import Inertia_Fibres
open Finset R3Spectral
namespace SparseHalfSuite.CycleIndex
open Schur
noncomputable section

def size (wrap : Bool) : ℕ := if wrap then 7 else 8
def kernelZ (wrap : Bool) (i j : Fin (size wrap)) : ℤ :=
  if i.val+1=j.val ∨ j.val+1=i.val ∨ (wrap=true ∧ ((i.val=0 ∧ j.val=6) ∨ (i.val=6 ∧ j.val=0))) then 1 else 0
def basis (wrap : Bool) (i : Fin (size wrap)) (j : Fin 4) : ℤ :=
  if wrap=true ∧ j.val=3 then ([-1,-1,1,1,-1,-1,1] : List ℤ)[i.val]!
  else if i.val=2*j.val then 1 else if i.val=2*j.val+1 then -1 else 0
def gentry (wrap : Bool) (i j : Fin 4) : ℤ :=
  if i=j then -2 else if (i.val+1=j.val ∨ j.val+1=i.val) ∧ (wrap=false ∨ (i.val<3 ∧ j.val<3)) then -1 else 0

theorem concrete_grams (wrap : Bool) : ∀ i j : Fin 4,
    (∑ p : Fin (size wrap),basis wrap p i*(∑ l : Fin (size wrap),kernelZ wrap p l*basis wrap l j))=
    gentry wrap i j := by cases wrap <;> decide

def four (q : V (Fin 3)×ℝ) : V (Fin 4) := fun i=>if h : i.val<3 then q.1 ⟨i.val,h⟩ else q.2
def fourMap : (V (Fin 3)×ℝ)→ₗ[ℝ]V (Fin 4) where
  toFun := four
  map_add' := by intro x y;funext i;by_cases small : i.val<3 <;> simp [four,small]
  map_smul' := by intro c x;funext i;by_cases small : i.val<3 <;> simp [four,small]

theorem gram_negative (w : Bool) (q : V (Fin 3)×ℝ) (nz : q≠0) :
    form (fun i j=>(gentry w i j:ℤ)) (four q) (four q)<0 := by
  let a := q.1 0
  let b := q.1 1
  let c := q.1 2
  let d := q.2
  have asSum (f : Fin 4→ℝ) : (∑ i,f i)=f 0+(f 1+(f 2+f 3)) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  have nonzero : ¬(a=0 ∧ b=0 ∧ c=0 ∧ d=0) := by
    rintro ⟨za,zb,zc,zd⟩;apply nz
    apply Prod.ext _ zd
    funext i;have cases : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases cases with rfl|rfl|rfl <;> assumption
  have compute : form (fun i j=>(gentry w i j:ℤ)) (four q) (four q)=
      if w=true then -(a+b)^2-(b+c)^2-a^2-c^2-2*d^2 else
        -(a+b)^2-(b+c)^2-(c+d)^2-a^2-d^2 := by
    have two (h : 2<3) : q.1 ⟨2,h⟩=q.1 2 := rfl
    cases w <;> simp only [form,row,asSum] <;> norm_num (config:={decide:=true}) [gentry,four,a,b,c,d] <;> simp only [two] <;> ring
  rw [compute]
  by_contra! h
  have vanish (x : ℝ) (bound : x^2≤0) : x=0 := by nlinarith only [bound,sq_nonneg x]
  split at h
  · have za := vanish a (by linarith only [h,sq_nonneg (a+b),sq_nonneg (b+c),sq_nonneg c,sq_nonneg d])
    have zc := vanish c (by linarith only [h,sq_nonneg (a+b),sq_nonneg (b+c),sq_nonneg a,sq_nonneg d])
    have zd := vanish d (by linarith only [h,sq_nonneg (a+b),sq_nonneg (b+c),sq_nonneg a,sq_nonneg c])
    rw [za,zc,zd] at h;norm_num at h
    exact nonzero ⟨za,by nlinarith,zc,zd⟩
  · have za := vanish a (by linarith only [h,sq_nonneg (a+b),sq_nonneg (b+c),sq_nonneg (c+d),sq_nonneg d])
    have zd := vanish d (by linarith only [h,sq_nonneg (a+b),sq_nonneg (b+c),sq_nonneg (c+d),sq_nonneg a])
    rw [za,zd] at h;norm_num at h
    exact nonzero ⟨za,by nlinarith [sq_nonneg (b+c),sq_nonneg c],by nlinarith [sq_nonneg (b+c),sq_nonneg b],zd⟩

theorem four_negative (w : Bool) :
    ¬IndexAtMost 3 (fun x=>form (fun i j=>(kernelZ w i j:ℤ)) x x) := by
  let B (i j : Fin (size w)) : ℝ := kernelZ w i j
  let U (i : Fin (size w)) (j : Fin 4) : ℝ := basis w i j
  have entries (i j : Fin 4) : product (fun j i=>U i j) (product B U) i j=(gentry w i j:ℤ) := by
    unfold product;dsimp [U,B];exact_mod_cast concrete_grams w i j
  intro index;apply index
  refine ⟨(frame U).comp fourMap,fun q nz=>?_⟩
  change form B (frame U (four q)) (frame U (four q))<0
  rw [pullback_form,show product (fun j i=>U i j) (product B U)=(fun i j=>(gentry w i j:ℝ)) from
    funext (fun i=>funext (entries i))]
  exact gram_negative w q nz
end
end SparseHalfSuite.CycleIndex
#print axioms SparseHalfSuite.CycleIndex.concrete_grams
#print axioms SparseHalfSuite.CycleIndex.gram_negative
#print axioms SparseHalfSuite.CycleIndex.four_negative
