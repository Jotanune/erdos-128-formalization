import PetersenCurve.Word

/- Regular bipartite links. Vertices of one part have the same weight
    1/b. Join opposite parts by b cyclic shifts on Fin n. -/
namespace L128.PetersenCurve.Examples
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000

variable {n b : ℕ}

def shift (b : ℕ) (u v : Fin n) : Prop := (v-u).val < b

theorem count_lt (hb : b≤n) :
    (∑ x : Fin n, if x.val < b then (1:ℝ) else 0)=b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hv : b<n := hb
    let z : Fin n := ⟨b,hv⟩
    have H (x : Fin n) :
        (if x.val<b+1 then (1:ℝ) else 0) =
          (if x.val<b then 1 else 0) + (if z=x then 1 else 0) := by
      simp only [show z=x ↔ b=x.val from Fin.ext_iff]
      split_ifs <;> norm_num <;> omega
    rw [sum_congr rfl (fun x _=>H x),sum_add_distrib,ih (by omega)]
    simp

variable [NeZero n]

theorem row (hb : b ≤ n) (x : Fin n) :
    (∑ y, if shift b x y then (1:ℝ) else 0)=b := by
  rw [←count_lt hb]
  exact Fintype.sum_equiv (Equiv.subRight x) _ _ (fun _=>by simp [shift])

theorem column (hb : b ≤ n) (y : Fin n) :
    (∑ x, if shift b x y then (1:ℝ) else 0)=b := by
  rw [←count_lt hb]
  exact Fintype.sum_equiv (Equiv.subLeft y) _ _ (fun _=>by simp [shift])

def link (b : ℕ) (f g : Fin n → ℝ) :=
  ∑ x,∑ y, if shift b x y then f x*g y else 0

theorem left_sum (hb : b≤n) (f : Fin n → ℝ) (c : ℝ) :
    link b f (fun _=>c) = (∑ x,f x)*c*b := by
  have E (x y : Fin n) : (if shift b x y then f x*c else 0) =
      (f x*c)*(if shift b x y then 1 else 0) := by split_ifs <;> simp
  simp only [link,E,←mul_sum,row hb,←sum_mul]

theorem right_sum (hb : b≤n) (g : Fin n → ℝ) (c : ℝ) :
    link b (fun _=>c) g = c*(∑ y,g y)*b := by
  have E (x y : Fin n) : (if shift b x y then c*g y else 0) =
      (c*g y)*(if shift b x y then 1 else 0) := by split_ifs <;> simp
  unfold link
  rw [sum_comm]
  simp only [E,←mul_sum,column hb,←sum_mul]

omit [NeZero n] in
theorem link_nonneg {f g : Fin n → ℝ} (hf : ∀ i,0≤f i) (hg : ∀ i,0≤g i) :
    0 ≤ link b f g := by
  refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
  split_ifs
  · exact mul_nonneg (hf _) (hg _)
  · exact le_rfl

theorem link_cost (hb : b≤n) (hp : 0<b) :
    link b (fun _ : Fin n=>1/(b:ℝ)) (fun _=>1/(b:ℝ)) = n/(b:ℝ) := by
  have hh : 0<(b:ℝ) := by exact_mod_cast hp
  rw [left_sum hb]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp
  ring

theorem link_lower {f g : Fin n → ℝ} (hb : b≤n) (hp : 0<b)
    (hf : ∀ i,f i≤1/(b:ℝ)) (hg : ∀ i,g i≤1/(b:ℝ)) :
    (∑ x,f x)+(∑ x,g x)-n/(b:ℝ) ≤ link b f g := by
  let c := 1/(b:ℝ)
  have he : link b f (fun _=>c) + link b (fun _=>c) g ≤
      link b f g + link b (fun _ : Fin n=>c) (fun _=>c) := by
    unfold link
    rw [←sum_add_distrib,←sum_add_distrib]
    refine sum_le_sum fun x _=>?_ 
    rw [←sum_add_distrib,←sum_add_distrib]
    refine sum_le_sum fun y _=>?_
    split_ifs
    · unfold c
      linarith only [mul_nonneg (sub_nonneg.mpr (hf x)) (sub_nonneg.mpr (hg y))]
    · exact le_rfl
  have h₀ : 0<(b:ℝ) := by exact_mod_cast hp
  unfold c at he
  rw [link_cost hb hp,left_sum hb,right_sum hb] at he
  have h₁ (x:ℝ) : x * (1/(b:ℝ)) * (b:ℝ)=x := by field_simp
  rw [h₁,mul_comm (1/(b:ℝ)),h₁] at he
  linarith only [he]

end
end L128.PetersenCurve.Examples
#print axioms L128.PetersenCurve.Examples.link_lower

