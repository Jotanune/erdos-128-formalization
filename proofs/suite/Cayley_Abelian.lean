import Cayley_RegularBlock
import Cayley_CharacterSpaces
open Finset R3Spectral
namespace SparseHalfSuite.Regular
noncomputable section
variable {G I : Type} [Group G]

def translationAction : LinearAction G G := ⟨translate,fun x=>by funext j;simp [translate],translate_mul⟩

theorem scalar_unique {x : I→ℂ} (nz : x≠0) {a b : ℂ} (same : a • x=b • x) : a=b := by
  obtain ⟨i,hi⟩ : ∃ i,x i≠0 := by
    by_contra! h;apply nz;funext i;exact h i
  have eq := congrFun same i
  change a*x i=b*x i at eq
  exact mul_right_cancel₀ hi eq

theorem character_on_line (π : LinearAction G I) {x : I→ℂ} (nz : x≠0)
    (line : ∀ g,∃ z : ℂ,z≠0 ∧ π.op g x=z • x) :
    ∃ χ : G→*ℂ, (∀ g,χ g≠0) ∧ ∀ g,π.op g x=χ g • x := by
  choose c non act using line
  have one : c 1=1 := scalar_unique nz (by rw [←act,π.one,one_smul])
  have mul g h : c (g*h)=c g*c h := by
    apply scalar_unique nz;rw [←act,π.mul,act h,map_smul,act g,smul_smul,mul_comm (c h)]
  exact ⟨⟨⟨c,one⟩,mul⟩,non,act⟩

theorem character_phase (χ : G→*ℂ) (nz : ∀ g,χ g≠0) :
    ∃ π : PhaseAction G Unit,∀ g,π.phase g ()=χ g := by
  let π : PhaseAction G Unit := ⟨fun _=>Equiv.refl _,fun g _=>χ g,fun g _=>nz g,
    fun _ _ _=>rfl,fun g h _=>by change χ (g*h)=χ h*χ g;rw [map_mul,mul_comm]⟩
  exact ⟨π,fun _=>rfl⟩

variable [Fintype G] [DecidableEq G]

theorem abelian_fourth (A : M G) (hs : symm A) (S : Finset G)
    (rows : ∀ f : V G,∀ g,row A f g=∑ s∈S,f (g*s))
    (inverse : ∀ s,s∈S ↔ s⁻¹∈S) (abelian : ∀ g h : G,g*h=h*g)
    (exponent : ∀ g : G,g^4=1) {ev : ℝ} (neg : ev<0)
    (ps : PSD (diagShift A (fun _=>ev))) (eig : ∃ f : V G,f≠0 ∧ ∀ g,row A f g=ev*f g) :
    beta A (uniform G)=((S.card:ℝ)+ev)/(8*orderR G) := by
  classical
  have central : CentralSet S := by intro s g;rw [abelian g s,mul_assoc,mul_inv_cancel,mul_one]
  obtain ⟨U,nu,stable,cost,_⟩ := least_regular_block A S rows central inverse eig
  have existsU : ∃ x∈U,x≠0 := by
    by_contra! h;apply nu;apply le_antisymm _ bot_le
    intro x hx;show x=0;exact h x hx
  obtain ⟨x,hx,xn,phase⟩ := simultaneous_characters (translationAction (G:=G)) univ 2
    (fun g _=>exponent g) (fun g _ h _=>abelian g h) U existsU (fun g _=>stable g)
  obtain ⟨χ,nz,action⟩ := character_on_line translationAction xn (fun g=>phase g (mem_univ _))
  have L := cost x hx
  change ∀ g,translate g x=χ g • x at action
  simp_rw [action] at L
  rw [←sum_smul] at L
  have trace := scalar_unique xn L
  have unit : ∀ g,phasesFour (χ g) := by
    intro g;apply Induced.fourth_values;rw [←map_pow,exponent,map_one]
  obtain ⟨π,formula⟩ := character_phase χ nz
  apply column_bisection π S () A hs rows neg ps
  · intro j;cases j
    have reduce (s : G) : (if π.perm s ()=() then π.phase s () else 0)=χ s := by simp [formula]
    simpa only [reduce,formula,if_true] using trace
  · intro g;rw [formula];exact unit g
end
end SparseHalfSuite.Regular
#print axioms SparseHalfSuite.Regular.scalar_unique
#print axioms SparseHalfSuite.Regular.character_on_line
#print axioms SparseHalfSuite.Regular.character_phase
#print axioms SparseHalfSuite.Regular.abelian_fourth
