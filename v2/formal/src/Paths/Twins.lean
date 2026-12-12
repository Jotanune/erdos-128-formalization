import Paths.Quotient

namespace L128.Paths.Plan
open Digits Digits.Expr
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {ι : Type*} [Fintype ι] (K : Kernel ι)

open Finset
open scoped Classical

def Key (i j : ι) := if 0<K.w j then K.W i j else 0
theorem key_eq {i j : ι} : Key K i = Key K j ↔ ∀ k,0<K.w k → K.W i k=K.W j k := by
  constructor
  · intro h k hk
    simpa [Key,hk] using congrFun h k
  · intro h
    funext k
    by_cases hk : 0<K.w k
    · simp [Key,hk,h k hk]
    simp [Key,hk]

theorem some_site : ∃ i, 0<K.w i := by
  by_contra! h
  have hh:=K.mass
  rw [sum_eq_zero (fun i _=>le_antisymm (h i) (K.nn i))] at hh
  norm_num at hh

def pick (f : ι → ℝ) :=
  if h : ∃ i, 0<K.w i ∧ Key K i=f then h.choose else (some_site K).choose

theorem pick_correct {i : ι} (hi : 0<K.w i) :
    0<K.w (pick K (Key K i)) ∧ Key K (pick K (Key K i))=Key K i := by
  have h : ∃ j, 0<K.w j ∧ Key K j = Key K i := ⟨i,hi,rfl⟩
  rw [pick,dif_pos h]
  exact h.choose_spec

def Canonical (c : Classes K) :=
  ∀ i j, 0<K.w i → 0<K.w j → (c.label i=c.label j ↔ K.p i j=K.r)

namespace Extremal
variable {K} {t : ℝ} (h : Extremal K t)
include h
theorem canonical : ∃ c : Classes K, Canonical K c := by
  let cl := fun i=>pick K (Key K i)
  let A := univ.filter (fun i=>0<K.w i ∧ cl i=i)
  have pos : ∀ i∈A,0<K.w i:=fun i hi=>(mem_filter.mp hi).2.1
  have good : ∀ i,0<K.w i → Key K (cl i)= Key K i:=fun i hi=>(pick_correct K hi).2
  have fixed : ∀ i∈A,cl i=i:=fun i hi=>(mem_filter.mp hi).2.2
  have mem : ∀ i,0<K.w i → cl i∈A := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,(pick_correct K hi).1,?_⟩
    exact congrArg (pick K) (good i hi)
  have agree : ∀ i j, 0<K.w i → 0<K.w j → K.W i j=K.W (cl i) (cl j) := by
    intro i j hi hj
    rw [←(key_eq K).mp (good i hi) j hj,K.sym (cl i) j,
      ←(key_eq K).mp (good j hj) (cl i) (pos _ (mem _ hi)),K.sym (cl j)]
  refine ⟨⟨A,cl,pos,mem,fixed,agree,fun i hi j hj=>h.binary (pos i hi) (pos j hj)⟩,?_⟩
  intro i j hi hj
  rw [h.equivalent hi hj,←key_eq K]
  constructor
  · intro e
    exact (good i hi).symm.trans ((congrArg (Key K) e).trans (good j hj))
  exact fun e=>congrArg (pick K) e

theorem nonedge {c : Classes K} (hc : Canonical K c)
    {i j : ι} (hi : i∈c.U) (hj : 0<K.w j) (hne : c.label j≠i)
    (hz : K.W i j=0) : K.p i j=K.r*rate t := by
  have h₀ : K.p i j≠K.r := by
    intro he
    have hh := (hc i j (c.pos _ hi) hj).mpr he
    exact hne (hh.symm.trans (c.fixed _ hi))
  exact (h.dichotomy (c.pos i hi) hj (by rw [hz];norm_num)).resolve_left h₀

theorem mass_equation {c : Classes K} (hc : Canonical K c) {i : ι} (hi : i∈c.U) :
    K.r*c.size i+K.r*rate t*(1-K.r-c.size i)=K.r^2 := by
  have he : K.av (K.p i)=K.r^2 := by rw [K.avg_p,regular_e K h.reg,h.reg i (c.pos _ hi),pow_two]
  let ρ := fun j=>if c.label j=i then (1:ℝ) else 0
  have ht : K.av ρ=c.size i:=rfl
  have hh : K.av (K.p i)=K.av (fun j=>K.r*ρ j+K.r*rate t*(1-K.W i j-ρ j)) := by
    apply K.supported_eq
    intro j hj
    dsimp only [ρ]
    by_cases h₁ : c.label j=i
    · have hp := (hc i j (c.pos i hi) hj).mp ((c.fixed _ hi).trans h₁.symm)
      have hz := (mul_eq_zero.mp (K.p_edge i j)).resolve_right
        (show K.p i j ≠ 0 by rw [hp];exact h.rp.ne')
      rw [if_pos h₁,hp,hz]
      ring
    rw [if_neg h₁]
    rcases h.binary (c.pos i hi) hj with e|e
    · rw [e,h.nonedge hc hi hj h₁ e]
      ring
    have hp := (mul_eq_zero.mp (K.p_edge i j)).resolve_left
      (show K.W i j ≠ 0 by rw [e];norm_num)
    rw [e,hp]
    ring
  rw [K.av_add,K.av_mul,K.av_mul,K.av_sub,K.av_sub,K.av_const,ht] at hh
  have hd : K.av (K.W i)=K.r:=h.reg i (c.pos i hi)
  rw [hd] at hh
  exact hh.symm.trans he
end Extremal

end
end L128.Paths.Plan
#print axioms L128.Paths.Plan.Extremal.canonical
#print axioms L128.Paths.Plan.Extremal.mass_equation
