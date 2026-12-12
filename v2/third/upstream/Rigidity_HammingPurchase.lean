import Rigidity_Walsh
import Main_Core
open Finset
namespace SparseHalfSuite.CubePurchase
noncomputable section

/-- Layers in the three-cube. The labels use bit order 0,1,2. -/
def distance (i j : Fin 8) :=
  ((List.range 3).filter (fun k=>i.val.testBit k != j.val.testBit k)).length
def near (a : Fin 8→ℝ) (i : Fin 8) := ∑ j,if distance i j=1 then a j else 0
def layer (a : Fin 8→ℝ) (i : Fin 8) (k : ℕ) := ∑ j,if distance i j=k then a j else 0

theorem cube_metric : (∀ i j : Fin 8,distance i j≤3) ∧
    (∀ i j : Fin 8,distance i j=0 ↔ i=j) ∧
    (∀ i j : Fin 8,distance i j=3 ↔ j.val=7-i.val) := by decide

theorem layer_sum (a : Fin 8→ℝ) (i : Fin 8) :
    (∑ j,a j)=a i+near a i+layer a i 2+a ⟨7-i.val,by omega⟩ := by
  let antip : Fin 8 := ⟨7-i.val,by omega⟩
  have far (j : Fin 8) : distance i j=3 ↔ j=antip := (cube_metric.2.2 i j).trans ⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩
  have polar : (∑ j,if distance i j=3 then a j else 0)=a antip := by simp [far]
  have zero : (∑ j,if distance i j=0 then a j else 0)=a i := by
    simp only [cube_metric.2.1,Finset.sum_ite_eq,mem_univ,if_true]
  change _=a i+near a i+layer a i 2+a antip
  rw [←polar,←zero];unfold near layer
  simp only [←sum_add_distrib]
  apply sum_congr rfl;intro j _
  have bound := cube_metric.1 i j
  have cases : distance i j=0 ∨ distance i j=1 ∨ distance i j=2 ∨ distance i j=3 := by omega
  rcases cases with h|h|h|h <;> simp [h]

def Bills (a : Fin 8→ℝ) (i : Fin 8) : Prop := ∀ f : Fin 8→ℝ,
  (∀ j,0≤f j ∧ f j≤a j) → (∑ j,f j)=1/5 →
    1/50≤(∑ j,(distance i j:ℝ)*f j)/10

/-- Proportional filling of any finite price layer realizes every quota
between zero and its mass, including a zero-mass layer. -/
theorem buy_layer {a : Fin 8→ℝ} (pos : ∀ i,0≤a i) (i : Fin 8) (k : ℕ)
    {q : ℝ} (q0 : 0≤q) (fits : q≤layer a i k) :
    ∃ f : Fin 8→ℝ,(∀ j,0≤f j ∧ f j ≤ (if distance i j=k then a j else 0)) ∧
      (∑ j,f j)=q ∧ (∑ j,(distance i j:ℝ)*f j)=(k:ℝ)*q := by
  let v (j : Fin 8) := if distance i j=k then a j else 0
  let M := layer a i k
  let t := q/M
  have vn j : 0≤v j := by unfold v;split <;> first | exact pos _ | rfl
  have mn : 0≤M := sum_nonneg (fun j _=>vn j)
  have pay : t*M=q := by
    rcases mn.eq_or_lt with z|p
    · have hq : q=0 := le_antisymm (fits.trans z.ge) q0
      simp [t,hq]
    · exact div_mul_cancel₀ _ p.ne'
  have t0 : 0≤t := div_nonneg q0 mn
  have t1 : t≤1 := by by_cases z : M=0; simp [t,z];exact (div_le_one (lt_of_le_of_ne mn (Ne.symm z))).mpr fits
  refine ⟨fun j=>t*v j,fun j=>⟨mul_nonneg t0 (vn j),mul_le_of_le_one_left (vn j) t1⟩,?_,?_⟩
  · rw [←mul_sum];exact pay
  · have eq j : (distance i j:ℝ)*(t*v j)=(k:ℝ)*(t*v j) := by
      by_cases good : distance i j=k <;> simp [v,good]
    rw [sum_congr rfl (fun j _=>eq j),←mul_sum,←mul_sum]
    exact congrArg ((k:ℝ)*·) pay

end
end SparseHalfSuite.CubePurchase
#print axioms SparseHalfSuite.CubePurchase.cube_metric
#print axioms SparseHalfSuite.CubePurchase.layer_sum
#print axioms SparseHalfSuite.CubePurchase.buy_layer
