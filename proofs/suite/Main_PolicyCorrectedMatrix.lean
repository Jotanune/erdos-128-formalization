import Main_PolicyCorrectedProgram
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def degreeOffset (D U : Array ℕ) (i : ℕ) : ℤ := (D[U[i]!]!:ℤ)-(D[U[U.size-1]!]!:ℤ)
def correctedReal (g : Graph) (D : Array ℕ) (L : ℕ) (U : Array ℕ) (i j : Fin U.size) : ℝ :=
  activeReal g U i j - (2*(degreeOffset D U i.val:ℝ)*(degreeOffset D U j.val:ℝ))/(L:ℝ)

theorem corrected_entries (g : Graph) (D : Array ℕ) (L : ℕ) (U : Array ℕ) :
    MatTruth (correctedMatrix g D L U) (correctedReal g D L U) := by
  refine ⟨by simp [correctedMatrix,makeM],?_⟩
  intro i
  refine ⟨by simp [correctedMatrix,makeM,makeV,i.isLt],?_⟩
  intro j
  change Encloses (atM (correctedMatrix g D L U) i.val j.val) _
  unfold correctedMatrix;rw [matrix_entry _ _ _ _ i.isLt j.isLt]
  let a:=if g.adj U[i.val]! U[j.val]! then one else z
  have adj : Encloses a (activeReal g U i j) := by
    by_cases edge : g.adj U[i.val]! U[j.val]!
    · simpa only [a,activeReal,edge,if_true,one,Int.cast_one] using whole 1
    · simpa only [a,activeReal,edge,if_false,z,Int.cast_zero] using whole 0
  by_cases zero : L=0
  · subst L;simpa [correctedReal,a] using adj
  · have off:=ratio (2*degreeOffset D U i.val*degreeOffset D U j.val) (L:ℤ) (by exact_mod_cast zero)
    push_cast at off
    simpa only [correctedReal,beq_eq_false_iff_ne.mpr zero,Bool.false_eq_true,if_false,degreeOffset] using difference adj off

theorem corrected_symmetric (g : Graph) (D : Array ℕ) (L : ℕ) (U : Array ℕ)
    (sy : symm (activeReal g U)) : symm (correctedReal g D L U) := by
  intro i j;unfold correctedReal;rw [sy i j];ring

theorem corrected_last {n : ℕ} (g : Graph) (D : Array ℕ) (L : ℕ) (U : Array ℕ) (size : U.size=n+1)
    (no : ∀ i : Fin U.size,(g.adj U[i.val]! U[i.val]!)=false) :
    resizeM size (correctedReal g D L U) (Fin.last n) (Fin.last n)=0 := by
  let k:=Fin.cast size.symm (Fin.last n)
  have last : k.val=U.size-1 := by change n=U.size-1;omega
  have off : degreeOffset D U k.val=0 := by simp [degreeOffset,last]
  change correctedReal g D L U k k=0
  simp only [correctedReal,activeReal,no k,off,Bool.false_eq_true,if_false,Int.cast_zero,mul_zero,zero_mul,zero_div,sub_zero]
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.corrected_entries
#print axioms SparseHalfSuite.ReplayBounds.corrected_symmetric
#print axioms SparseHalfSuite.ReplayBounds.corrected_last
