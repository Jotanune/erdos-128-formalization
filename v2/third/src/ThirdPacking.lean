import ThirdColourKernel
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Census
open Minimum PathStructure DegreeReduction
abbrev V₁₂ := Fin 12
abbrev Rel₁₂ := V₁₂ → V₁₂ → Prop
variable {E : Rel₁₂} {p n m d : ℕ}


/-- The lower triangle of a partially exposed labelled graph. -/
def row (p i : ℕ) := (p >>> (12*i)) % 2^12
def Prefix (E : Rel₁₂) (p n : ℕ) := ∀ i j : V₁₂,
    (row p j).testBit i = true ↔ i.val<n ∧ i<j ∧ E i j

def weave : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,x => (x % 2) ||| (weave k (x >>> 1) <<< 12)
def append (p n x : ℕ) := p ||| (weave 12 (x <<< (n+1)) <<< n)

theorem row_bit (p i j : ℕ) (b : j<12) :
    (row p i).testBit j = p.testBit (12*i+j) := by
  simp only [row,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,b,decide_true,Bool.true_and]

theorem weave_bit (a x b : ℕ) :
    (weave a x).testBit b = true ↔ b%12=0 ∧ b/12<a ∧ x.testBit (b/12)=true := by
  induction a generalizing b x with
  | zero => simp [weave]
  | succ a ih =>
    rw [weave,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,ih,
        Nat.testBit_shiftRight,show 2=2^1 by decide,Nat.testBit_mod_two_pow]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    by_cases h : b<12
    · have h₀ : b/12=0 := by omega
      have h₁ : b%12=b := Nat.mod_eq_of_lt h
      rw [h₀,h₁]
      by_cases z : b=0
      · simp [z]
      · simp [show ¬b<1 by omega,show ¬b≥12 by omega,z]
    · rw [show (b-12)%12=b%12 by omega,show 1+(b-12)/12=b/12 by omega]
      simp only [show ¬b<1 by omega,show b≥12 by omega,true_and,false_and,false_or]
      have h₁ : (b-12)/12 < a ↔ b/12 < a+1 := by omega
      rw [h₁]

theorem new_bit {n : ℕ} (a : n<12) (i j : V₁₂) (x : ℕ) :
    (weave 12 (x <<< (n+1)) <<< n).testBit (12*j.val+i.val) = true ↔
      i.val=n ∧ n<j.val ∧ x.testBit (j.val-(n+1))=true := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,weave_bit,
      Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  by_cases eq : i.val=n
  · rw [eq,show 12*j.val+n-n=12*j.val by omega,show 12*j.val/12=j.val by omega]
    simp [show 12*j.val+n≥n by omega,j.isLt,Nat.succ_le_iff]
  · have off : ¬ (12*j.val+i.val≥n ∧ (12*j.val+i.val-n)%12=0) := by omega
    exact iff_of_false (fun h => off ⟨h.1,h.2.1⟩) (fun h => eq h.1)

theorem extend (a : n<12) (h : Prefix E p n) (x : ℕ)
    (matchRow : ∀ j : V₁₂, n<j.val →
      (x.testBit (j.val-(n+1))=true ↔ E ⟨n,a⟩ j)) :
    Prefix E (append p n x) (n+1) := by
  intro i j
  rw [append,row_bit _ _ _ i.isLt,Nat.testBit_or,Bool.or_eq_true,←row_bit _ _ _ i.isLt,
      h i j,new_bit a]
  constructor
  · rintro (⟨low,lt,hit⟩|⟨eq,lt,hit⟩)
    · exact ⟨by omega,lt,hit⟩
    · have is : i=⟨n,a⟩:=Fin.ext eq
      rw [is]
      exact ⟨Nat.lt_succ_self _,lt,(matchRow j lt).mp hit⟩
  · rintro ⟨low,lt,hit⟩
    by_cases old : i.val<n
    · exact Or.inl ⟨old,lt,hit⟩
    · have eq : i.val=n := by omega
      have is : i=⟨n,a⟩:=Fin.ext eq
      rw [is] at hit lt
      exact Or.inr ⟨eq,lt,(matchRow j lt).mpr hit⟩

theorem empty (E : Rel₁₂) : Prefix E 0 0 := by
  intro i j
  rw [row_bit _ _ _ i.isLt]
  simp

end SparseHalfSuite.Graphon.Third.Census
#print axioms SparseHalfSuite.Graphon.Third.Census.row_bit
#print axioms SparseHalfSuite.Graphon.Third.Census.weave_bit
#print axioms SparseHalfSuite.Graphon.Third.Census.new_bit
#print axioms SparseHalfSuite.Graphon.Third.Census.extend
#print axioms SparseHalfSuite.Graphon.Third.Census.empty
