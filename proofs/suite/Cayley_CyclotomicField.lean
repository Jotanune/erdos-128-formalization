import Cayley_DyadicIndependence
import Mathlib.Algebra.Field.Subfield.Defs
open Polynomial
namespace SparseHalfSuite.Dyadic
noncomputable section

structure FractionAt (z x : ℂ) where
  num : ℤ[X]
  den : ℤ[X]
  nonzero : value den z≠0
  represents : value num z/value den z=x

def fraction_one (z : ℂ) : FractionAt z 1 := ⟨1,1,by simp [value],by simp [value]⟩
def fraction_zero (z : ℂ) : FractionAt z 0 := ⟨0,1,by simp [value],by simp [value]⟩
def fraction_add {z x y : ℂ} (f : FractionAt z x) (g : FractionAt z y) : FractionAt z (x+y) :=
  ⟨f.num*g.den+g.num*f.den,f.den*g.den,by simpa [value] using mul_ne_zero f.nonzero g.nonzero,by
    apply Eq.trans _ (congrArg₂ (·+·) f.represents g.represents)
    simp only [value,eval₂_add,eval₂_mul]
    change (_+_)/(value f.den z*value g.den z)=value f.num z/value f.den z+value g.num z/value g.den z
    field_simp [f.nonzero,g.nonzero];rfl⟩
def fraction_mul {z x y : ℂ} (f : FractionAt z x) (g : FractionAt z y) : FractionAt z (x*y) :=
  ⟨f.num*g.num,f.den*g.den,by simpa [value] using mul_ne_zero f.nonzero g.nonzero,by
    apply Eq.trans _ (congrArg₂ (·*·) f.represents g.represents);simp only [value,eval₂_mul,mul_div_mul_comm]⟩
def fraction_neg {z x : ℂ} (f : FractionAt z x) : FractionAt z (-x) :=
  ⟨-f.num,f.den,f.nonzero,by apply Eq.trans _ (congrArg Neg.neg f.represents);simp [value,neg_div]⟩

def cyclo (z : ℂ) : Subfield ℂ where
  carrier := {x | Nonempty (FractionAt z x)}
  one_mem' := ⟨fraction_one z⟩
  zero_mem' := ⟨fraction_zero z⟩
  add_mem' := fun ⟨f⟩ ⟨g⟩=>⟨fraction_add f g⟩
  mul_mem' := fun ⟨f⟩ ⟨g⟩=>⟨fraction_mul f g⟩
  neg_mem' := fun ⟨f⟩=>⟨fraction_neg f⟩
  inv_mem' := by
    rintro x ⟨f⟩
    by_cases zero : x=0
    · rw [zero,inv_zero];exact ⟨fraction_zero z⟩
    · have nz : value f.num z≠0 := by intro e;apply zero;rw [←f.represents,e,zero_div]
      exact ⟨⟨f.den,f.num,nz,by apply Eq.trans _ (congrArg Inv.inv f.represents);rw [inv_div]⟩⟩

theorem generator_mem (z : ℂ) : z∈cyclo z := ⟨⟨X,1,by simp [value],by simp [value]⟩⟩

theorem contains_generator (z : ℂ) (K : Subfield ℂ) (inK : z∈K) : cyclo z≤K := by
  have evaluations (p : ℤ[X]) : value p z∈K := by
    induction p using Polynomial.induction_on' with
    | add f g hf hg => simpa [value] using K.add_mem hf hg
    | monomial n a => simpa [value] using K.mul_mem (K.intCast_mem a) (K.pow_mem inK n)
  rintro x ⟨f⟩;rw [←f.represents];exact K.div_mem (evaluations _) (evaluations _)

def fractionValue {z x : ℂ} (f : FractionAt z x) (u : ℂ) := value f.num u/value f.den u

theorem transport_den {k : ℕ} {z u x : ℂ} (prim : z^(2^k)= -1) (other : u^(2^k)= -1)
    (f : FractionAt z x) : value f.den u≠0 := fun h=>f.nonzero (move_root other prim _ h)

theorem transport_equal {k : ℕ} {z u x : ℂ} (prim : z^(2^k)= -1) (other : u^(2^k)= -1)
    (f g : FractionAt z x) : fractionValue f u=fractionValue g u := by
  have eq := (div_eq_div_iff f.nonzero g.nonzero).mp (f.represents.trans g.represents.symm)
  let p := f.num*g.den-g.num*f.den
  have root : value p z=0 := by simpa [value,p] using sub_eq_zero.mpr eq
  have out := move_root prim other p root
  apply (div_eq_div_iff (transport_den prim other f) (transport_den prim other g)).mpr
  exact sub_eq_zero.mp (by simpa [value,p] using out)

def changed {k : ℕ} {z u x : ℂ} (prim : z^(2^k)= -1) (other : u^(2^k)= -1)
    (f : FractionAt z x) : FractionAt u (fractionValue f u) := ⟨f.num,f.den,transport_den prim other f,rfl⟩

def chooseFrac {z : ℂ} (x : cyclo z) : FractionAt z x.val := Classical.choice x.property

def transport {k : ℕ} {z u : ℂ} (prim : z^(2^k)= -1) (other : u^(2^k)= -1) (x : cyclo z) : cyclo u :=
  ⟨fractionValue (chooseFrac x) u,⟨changed prim other (chooseFrac x)⟩⟩

theorem transport_value {k : ℕ} {z u : ℂ} (prim : z^(2^k)= -1) (other : u^(2^k)= -1)
    (x : cyclo z) (f : FractionAt z x.val) : (transport prim other x).val=fractionValue f u :=
  transport_equal prim other (chooseFrac x) f

def fieldEquiv {k : ℕ} {z u : ℂ} (prim : z^(2^k)= -1) (other : u^(2^k)= -1) : cyclo z≃+*cyclo u where
  toFun := transport prim other
  invFun := transport other prim
  left_inv x := by
    apply Subtype.ext
    let f := chooseFrac x
    let g : FractionAt u (transport prim other x).val := changed prim other f
    exact (transport_value other prim (transport prim other x) g).trans f.represents
  right_inv x := by
    apply Subtype.ext
    let f := chooseFrac x
    let g : FractionAt z (transport other prim x).val := changed other prim f
    exact (transport_value prim other (transport other prim x) g).trans f.represents
  map_mul' x y := by
    apply Subtype.ext
    rw [transport_value prim other _ (fraction_mul (chooseFrac x) (chooseFrac y))]
    change _=fractionValue _ u*fractionValue _ u
    simp [fractionValue,fraction_mul,value,mul_div_mul_comm]
  map_add' x y := by
    apply Subtype.ext
    rw [transport_value prim other _ (fraction_add (chooseFrac x) (chooseFrac y))]
    change _=fractionValue _ u+fractionValue _ u
    have d := transport_den prim other (chooseFrac x)
    have e := transport_den prim other (chooseFrac y)
    simp only [fractionValue,fraction_add,value,eval₂_mul,eval₂_add]
    dsimp [value] at d e
    field_simp [d,e]

theorem maps_generator {k : ℕ} {z u : ℂ} (prim : z^(2^k)= -1) (other : u^(2^k)= -1) :
    (fieldEquiv prim other ⟨z,generator_mem z⟩).val=u := by
  let f : FractionAt z z := ⟨X,1,by simp [value],by simp [value]⟩
  exact (transport_value prim other ⟨z,generator_mem z⟩ f).trans (by simp [fractionValue,f,value])
end
end SparseHalfSuite.Dyadic
#print axioms SparseHalfSuite.Dyadic.generator_mem
#print axioms SparseHalfSuite.Dyadic.contains_generator
#print axioms SparseHalfSuite.Dyadic.transport_den
#print axioms SparseHalfSuite.Dyadic.transport_equal
#print axioms SparseHalfSuite.Dyadic.transport_value
#print axioms SparseHalfSuite.Dyadic.maps_generator
