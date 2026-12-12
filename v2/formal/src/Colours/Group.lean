import Colours.Separation

namespace L128.Colours
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ} {χ : V → Fin 3}

open L128.Host

abbrev item (n : ℕ) := Fin (n+1)
def asMap (n d : ℕ) (i : item n) : item n :=
  ⟨atPos d i.val % (n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem asMap_eq {n d : ℕ} {σ : Equiv.Perm (item n)}
    (h : ∀ i,(σ i).val = atPos d i.val) : asMap n d = σ := by
  funext i
  apply Fin.ext
  exact (congrArg (· % (n+1)) (h i).symm).trans (Nat.mod_eq_of_lt (σ i).isLt)

def collect (ds : List ℕ) (f : ℕ → Due) : Due :=
  ds.foldr (fun a z=>f a+z) 0

theorem collect_pay (ds : List ℕ) (f : ℕ → Due) (t : ℝ) :
    (collect ds f).pay t=∑ i:Fin ds.length,(f (ds.get i)).pay t := by
  induction ds with
  | nil => simp [collect,Due.pay,show (0:Due)=⟨0,0⟩ from rfl]
  | cons d ds ih =>
    change (f d+collect ds f).pay t=_
    rw [pay_add,ih]
    exact (Fin.sum_univ_succ (n:=ds.length) (fun i=>(f ((d::ds).get i)).pay t)).symm

theorem perm_pay (n : ℕ) (ds : List ℕ) (h : complete (n+1) ds=true)
    (f : (item n → item n) → Due) (t : ℝ) :
    (collect ds (fun a=>f (asMap n a))).pay t=
      ∑ σ : Equiv.Perm (item n), (f σ).pay t := by
  obtain ⟨e,he⟩ := bijection h
  rw [collect_pay]
  apply Fintype.sum_equiv e
  intro i
  rw [asMap_eq (he i)]

variable {L C : List ℕ}

def group (L C : List ℕ) (q : Bill) (v : View) (j : Fin 6) : Due :=
  collect L (fun x=>if asMap 5 x 0=j then
     collect C (fun y=>q (v.order (asMap 5 x) (asMap 2 y))) else 0)

def Due.top (z : Due) := max z.low z.high

theorem Due.pay_le (z : Due) {t : ℝ} (ht : 0≤t ∧ t≤1) :
    z.pay t ≤ (z.top:ℝ) := by
  have a : (z.low:ℝ)≤z.top := by exact_mod_cast le_max_left z.low z.high
  have b : (z.high:ℝ)≤z.top := by exact_mod_cast le_max_right z.low z.high
  unfold pay
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left b ht.1]

theorem group_pay (hl : complete 6 L=true) (hc : complete 3 C=true)
    (q : Bill) (v : View) (j : Fin 6) (t : Fin 6 → ℝ) :
    (group L C q v j).pay (t j)=
    ∑ σ : Order, if σ 0=j then ∑ τ : Names,(q (v.order σ τ)).pay (t (σ 0)) else 0 := by
  let f:=fun σ:Fin 6→Fin 6=>if σ 0=j then
     collect C (fun y=>q (v.order σ (asMap 2 y))) else 0
  rw [show group L C q v j=collect L (fun x=>f (asMap 5 x)) from rfl,perm_pay 5 L hl f]
  apply sum_congr rfl
  intro σ _
  by_cases same : σ 0=j
  · simp only [f,same,if_true]
    exact perm_pay 2 C hc (fun τ=>q (v.order σ τ)) (t j)
  · simp only [f,if_neg same]
    change Due.pay ⟨0,0⟩ _=0
    simp [Due.pay]

end
end L128.Colours
#print axioms L128.Colours.group_pay
#print axioms L128.Colours.Due.pay_le
