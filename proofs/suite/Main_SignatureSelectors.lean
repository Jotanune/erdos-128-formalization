import Main_SignatureRealWeights
import Inertia_Fibres
open Finset R3Spectral
namespace SparseHalfSuite.Signatures
noncomputable section
variable {I : Type} [Fintype I]

def signature (E : I→I→Bool) {n : ℕ} (a : Fin n→I) (i : I) := fun j=>E (a j) i
def occupied (E : I→I→Bool) (w : V I) {n : ℕ} (a : Fin n→I) (p : (Fin n→Bool)→ℝ) :=
  fun i=>w i*p (signature E a i)
def charges (A : M I) (E : I→I→Bool) (w : V I) (n : ℕ) : Set ℝ :=
  {z|∃ (a : Fin n→I) (p : (Fin n→Bool)→ℝ),(∀ s,0≤p s ∧ p s≤1) ∧
     (∑ i,occupied E w a p i)=1/2 ∧ z=energy A (occupied E w a p)}
def minimum (A : M I) (E : I→I→Bool) (w : V I) (n : ℕ) := sInf (charges A E w n)

theorem bdd_charges (A : M I) (E : I→I→Bool) {w : V I} (hw : capacities w) (n : ℕ) :
    beta A w∈lowerBounds (charges A E w n) := by
  rintro _ ⟨a,p,hp,mass,rfl⟩
  apply beta_le hw
  exact ⟨fun i=>⟨mul_nonneg (hw.1 i) (hp _).1,mul_le_of_le_one_right (hw.1 i) (hp _).2⟩,mass⟩

theorem uniform_charge [Nonempty I] (A : M I) (E : I→I→Bool) {w : V I} (hw : capacities w) (n : ℕ) :
    energy A w/4∈charges A E w n := by
  classical
  refine ⟨fun _=>Classical.arbitrary I,fun _=>1/2,fun _=>by norm_num,?_,?_⟩
  · simp only [occupied,←sum_mul,hw.2,one_mul]
  · have same : (fun i=>w i*(1/2:ℝ))=(fun i=>(1/2:ℝ)*w i):=by funext i;ring
    change energy A w/4=energy A (fun i=>w i*(1/2:ℝ))
    rw [same];simp only [energy,R4Rounding.costScale];ring

theorem zero_references [Nonempty I] (A : M I) (E : I→I→Bool) {w : V I} (hw : capacities w) :
    minimum A E w 0=energy A w/4 := by
  classical
  have lower : energy A w/4∈lowerBounds (charges A E w 0):=by
    rintro _ ⟨a,p,_,mass,rfl⟩
    let s : Fin 0→Bool:=Fin.elim0
    have same i : signature E a i=s:=Subsingleton.elim _ _
    simp only [occupied,same,←sum_mul,hw.2,one_mul] at mass
    have occ : occupied E w a p=fun i=>(1/2:ℝ)*w i:=by funext i;simp only [occupied,same,mass];ring
    rw [occ];simp only [energy,R4Rounding.costScale];apply le_of_eq;ring
  exact le_antisymm (csInf_le ⟨_,lower⟩ (uniform_charge A E hw 0))
    (le_csInf ⟨_,uniform_charge A E hw 0⟩ lower)

theorem refine_references [Nonempty I] (A : M I) (E : I→I→Bool) {w : V I} (hw : capacities w) (n : ℕ) :
    beta A w≤minimum A E w (n+1) ∧ minimum A E w (n+1)≤minimum A E w n := by
  classical
  have lower:=bdd_charges A E hw (n+1)
  refine ⟨le_csInf ⟨_,uniform_charge A E hw (n+1)⟩ lower,le_csInf ⟨_,uniform_charge A E hw n⟩ ?_⟩
  rintro z ⟨a,p,pos,mass,price⟩
  apply csInf_le ⟨_,lower⟩
  let b : Fin (n+1)→I:=Fin.snoc (α:=fun _=>I) a (Classical.arbitrary I)
  let t (r : Fin (n+1)→Bool):=p (fun j=>r j.castSucc)
  have project (i : I) : (fun j : Fin n=>signature E b i j.castSucc)=signature E a i:=by
    funext j;simp [signature,b]
  have same : occupied E w b t=occupied E w a p:=by funext i;simp only [occupied,t,project]
  exact ⟨b,t,fun r=>pos _,by rwa [same],by rwa [same]⟩

theorem separating_references [Nonempty I] (A : M I) (E : I→I→Bool) {w : V I} (hw : capacities w)
    {n : ℕ} (a : Fin n→I) (separate : Function.Injective (signature E a)) : minimum A E w n=beta A w := by
  classical
  obtain ⟨f,hf,fee,_⟩:=optimum A hw
  let v (s : Fin n→Bool):=Function.invFun (signature E a) s
  let p (s : Fin n→Bool):=f (v s)/w (v s)
  have coeff (i : I) : 0≤f i/w i ∧ f i/w i≤1 ∧ w i*(f i/w i)=f i:=by
    rcases (hw.1 i).eq_or_lt with e|h
    · have zero:=le_antisymm ((hf.1 i).2.trans_eq e.symm) (hf.1 i).1
      simp [zero,e.symm]
    · exact ⟨div_nonneg (hf.1 i).1 h.le,(div_le_one h).mpr (hf.1 i).2,by field_simp⟩
  have occ : occupied E w a p=f:=by
    funext i;dsimp only [occupied,p,v]
    rw [Function.leftInverse_invFun separate];exact (coeff i).2.2
  have row : beta A w∈charges A E w n:=
    ⟨a,p,fun s=>⟨(coeff (v s)).1,(coeff (v s)).2.1⟩,by rw [occ];exact hf.2,by rw [occ,fee]⟩
  have lower:=bdd_charges A E hw n
  exact le_antisymm (csInf_le ⟨_,lower⟩ row) (le_csInf ⟨_,row⟩ lower)
end
end SparseHalfSuite.Signatures
#print axioms SparseHalfSuite.Signatures.bdd_charges
#print axioms SparseHalfSuite.Signatures.uniform_charge
#print axioms SparseHalfSuite.Signatures.zero_references
#print axioms SparseHalfSuite.Signatures.refine_references
#print axioms SparseHalfSuite.Signatures.separating_references
