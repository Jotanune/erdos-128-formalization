import R3_Extremum
open Finset
namespace R3Spectral
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def corr : Set (M ι) := {X | symm X ∧ (∀ i, X i i=1) ∧ PSD X}
def dotCost (C X : M ι) := ∑ i, ∑ j, C i j * X i j
def gramCost (A : M ι) (w : V ι) (X : M ι) := (form A w w+
    dotCost (fun i j => w i*A i j*w j) X)/2

theorem form_unit (H : M ι) (i j : ι) :
    form H (fun a => if i=a then 1 else 0) (fun b => if j=b then 1 else 0) = H i j := by
  classical
  simp [form,row,mul_ite,ite_mul]

theorem corr_entry {X : M ι} (h : X∈corr) (i j : ι) : -1≤X i j ∧ X i j≤1 := by
  let e (i j : ι) : ℝ := if i=j then 1 else 0
  have p (s : ℝ) := h.2.2 (fun a => 1*e i a+s*e j a)
  have f (s : ℝ) : 0≤1+s*s+2*s*X i j := by
    have := p s
    rw [form_add_left,form_add_right,form_add_right] at this
    simp only [e,form_unit,h.2.1,h.1 j i] at this
    linarith
  constructor <;> linarith [f 1,f (-1)]

theorem corr_compact : IsCompact (corr (ι:=ι)) := by
  let neg : M ι := fun _ _ => -1
  let pos : M ι := fun _ _ => 1
  apply (isCompact_Icc (a:=neg) (b:=pos)).of_isClosed_subset
  · have eq : corr (ι:=ι) = (⋂ i, ⋂ j, {X : M ι | X i j=X j i}) ∩
        ((⋂ i, {X : M ι | X i i=1}) ∩ (⋂ y : V ι, {X : M ι | 0≤form X y y})) := by
      ext X
      simp only [corr,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,symm,PSD]
    rw [eq]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (by fun_prop) (by fun_prop)) ?_
    apply IsClosed.inter
    · exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
    · apply isClosed_iInter
      intro y
      apply isClosed_le continuous_const
      unfold form row
      fun_prop
  · intro X h
    exact ⟨fun i j => (corr_entry h i j).1,fun i j => (corr_entry h i j).2⟩

theorem ones_corr : (fun _ _ : ι => (1:ℝ))∈corr := by
  refine ⟨fun _ _ => rfl,fun _ => rfl,?_⟩
  intro y
  simpa [form,row,← Finset.sum_mul] using mul_self_nonneg (∑ i,y i)

theorem minimum_exists (A : M ι) (w : V ι) :
    ∃ X ∈ corr, IsMinOn (gramCost A w) corr X := by
  apply corr_compact.exists_isMinOn ⟨_,ones_corr⟩
  apply Continuous.continuousOn
  unfold gramCost dotCost
  fun_prop

def warp (s x : ℝ) := (1-s^2*x^2)/(1+s^2*x^2)
def fresh (s x : ℝ) := 2*s*x/(1+s^2*x^2)
theorem circles (s x : ℝ) : warp s x^2+fresh s x^2=1 := by
  have h : 0<1+s^2*x^2 := by positivity
  unfold warp fresh
  field_simp
  ring

def twisted (X : M ι) (z : V ι) (s : ℝ) : M ι := fun i j =>
    warp s (z i)*X i j*warp s (z j)+fresh s (z i)*fresh s (z j)
theorem twisted_corr {X : M ι} (hx : X∈corr) (z : V ι) (s : ℝ) : twisted X z s∈corr := by
  refine ⟨?_,?_,?_⟩
  · intro i j
    simp only [twisted,hx.1 j i]
    ring
  · intro i
    simp only [twisted,hx.2.1,mul_one]
    nlinarith only [circles s (z i)]
  · intro y
    have eq : form (twisted X z s) y y = form X (fun i => y i*warp s (z i)) (fun i => y i*warp s (z i))+
        (∑ i, y i*fresh s (z i))*(∑ i,y i*fresh s (z i)) := by
      unfold form row twisted
      simp only [Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [eq]
    exact add_nonneg (hx.2.2 _) (mul_self_nonneg _)

def slope (X : M ι) (z : V ι) (s : ℝ) : M ι := fun i j =>
    (4*z i*z j-2*((z i)^2+(z j)^2)*X i j)/((1+s^2*(z i)^2)*(1+s^2*(z j)^2))
theorem secant (X : M ι) (z : V ι) (s : ℝ) (i j : ι) :
    twisted X z s i j-X i j=s^2*slope X z s i j := by
  have hi : 0<1+s^2*(z i)^2 := by positivity
  have hj : 0<1+s^2*(z j)^2 := by positivity
  unfold twisted slope warp fresh
  field_simp
  ring
end
end R3Spectral
