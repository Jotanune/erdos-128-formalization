import Cayley_Column
namespace SparseHalfSuite.Induced
open Regular
noncomputable section
variable {G : Type} [Group G]

def rel (H : Subgroup G) : Setoid G where
  r g h := g⁻¹*h∈H
  iseqv := {
    refl := fun g=>by rw [inv_mul_cancel];exact H.one_mem
    symm := fun {g h} p=>by simpa using H.inv_mem p
    trans := fun {g h k} p q=>by simpa [mul_assoc] using H.mul_mem p q }

abbrev Cosets (H : Subgroup G) := Quotient (rel H)
def coset (H : Subgroup G) (g : G) : Cosets H := Quotient.mk _ g

theorem coset_eq (H : Subgroup G) (g h : G) : coset H g=coset H h ↔ g⁻¹*h∈H :=
  ⟨fun h=>Quotient.exact h,fun p=>@Quotient.sound G (rel H) g h p⟩

def shift (H : Subgroup G) (g : G) : Cosets H→Cosets H :=
  Quotient.map (g*·) (fun x y h=>show (g*x)⁻¹*(g*y)∈H by simpa [mul_assoc] using h)

theorem shift_mk (H : Subgroup G) (g h : G) : shift H g (coset H h)=coset H (g*h) := rfl
theorem shift_mul (H : Subgroup G) (g h : G) (j : Cosets H) :
    shift H (g*h) j=shift H g (shift H h j) := by
  induction j using Quotient.inductionOn with
  | _ k => change coset H ((g*h)*k)=coset H (g*(h*k));rw [mul_assoc]
theorem shift_one (H : Subgroup G) (j : Cosets H) : shift H 1 j=j := by
  induction j using Quotient.inductionOn with
  | _ k => change coset H (1*k)=coset H k;rw [one_mul]

def permutation (H : Subgroup G) (g : G) : Equiv.Perm (Cosets H) where
  toFun := shift H g
  invFun := shift H g⁻¹
  left_inv := fun j=>by rw [←shift_mul,inv_mul_cancel,shift_one]
  right_inv := fun j=>by rw [←shift_mul,mul_inv_cancel,shift_one]

def representative (H : Subgroup G) (j : Cosets H) : G := by
  classical
  exact if j=coset H 1 then 1 else j.out

theorem rep_mk (H : Subgroup G) (j : Cosets H) : coset H (representative H j)=j := by
  classical
  unfold representative;split
  · next h=>exact h.symm
  · exact Quotient.out_eq _

theorem rep_one (H : Subgroup G) : representative H (coset H 1)=1 := by
  classical
  simp [representative]

def factor (H : Subgroup G) (g : G) (j : Cosets H) : H :=
  ⟨(representative H (shift H g j))⁻¹*(g*representative H j),by
    apply (coset_eq H _ _).mp
    rw [rep_mk,←shift_mk,rep_mk]⟩

theorem factor_mul (H : Subgroup G) (g h : G) (j : Cosets H) :
    factor H (g*h) j=factor H g (shift H h j)*factor H h j := by
  apply Subtype.ext
  change (representative H (shift H (g*h) j))⁻¹*((g*h)*representative H j)=
    ((representative H (shift H g (shift H h j)))⁻¹*(g*representative H (shift H h j)))*
      ((representative H (shift H h j))⁻¹*(h*representative H j))
  simp [shift_mul,mul_assoc]

def characterAction (H : Subgroup G) (χ : H→*ℂˣ) : PhaseAction G (Cosets H) where
  perm := permutation H
  phase g j := (χ (factor H g j):ℂ)
  unit g j := Units.ne_zero _
  perm_mul := shift_mul H
  phase_mul g h j := by rw [factor_mul,map_mul,Units.val_mul,mul_comm];rfl

theorem fourth_values (z : ℂ) (root : z^4=1) : phasesFour z := by
  have zero : ((z-1)*(z+1))*((z-Complex.I)*(z+Complex.I))=0 := by
    have eq : ((z-1)*(z+1))*((z-Complex.I)*(z+Complex.I))=(z^2-1)*(z^2-Complex.I^2) := by ring
    rw [eq,Complex.I_sq];linear_combination root
  rcases mul_eq_zero.mp zero with r|r <;> rcases mul_eq_zero.mp r with s|s
  · exact Or.inl (sub_eq_zero.mp s)
  · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left s))
  · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp s)))
  · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left s)))

theorem phase_order (H : Subgroup G) (χ : H→*ℂˣ) (m : ℕ) (exponent : ∀ g : G,g^m=1)
    (g : G) (j : Cosets H) : ((characterAction H χ).phase g j)^m=1 := by
  have h : (factor H g j)^m=1 := Subtype.ext (exponent _)
  have e := congrArg (fun u : H=>(χ u:ℂ)) h
  simpa [characterAction] using e

theorem character_at_origin (H : Subgroup G) (χ : H→*ℂˣ) (h : H) :
    (characterAction H χ).perm h (coset H 1)=coset H 1 ∧
    (characterAction H χ).phase h (coset H 1)=(χ h:ℂ) := by
  have eq : shift H (h:G) (coset H 1)=coset H 1 := by
    rw [shift_mk,mul_one];apply (coset_eq H _ _).mpr;simp
  have f : factor H (h:G) (coset H 1)=h := by
    apply Subtype.ext;change (representative H (shift H (h:G) _))⁻¹*(_*representative H _)=_
    rw [eq,rep_one];simp
  exact ⟨eq,congrArg (fun z : H=>(χ z:ℂ)) f⟩
end
end SparseHalfSuite.Induced
#print axioms SparseHalfSuite.Induced.coset_eq
#print axioms SparseHalfSuite.Induced.shift_mk
#print axioms SparseHalfSuite.Induced.shift_mul
#print axioms SparseHalfSuite.Induced.shift_one
#print axioms SparseHalfSuite.Induced.rep_mk
#print axioms SparseHalfSuite.Induced.rep_one
#print axioms SparseHalfSuite.Induced.factor_mul
#print axioms SparseHalfSuite.Induced.fourth_values
#print axioms SparseHalfSuite.Induced.phase_order
#print axioms SparseHalfSuite.Induced.character_at_origin
