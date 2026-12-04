import Rigidity_SupportAlternative
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Tetra
noncomputable section

def modified (i j : Fin 4) (q : Fin 4→ℝ) (k : Fin 4) : ℝ :=
  if k=i then 2*q i else if k=j then q j-q i else q k
def midpoint (i j : Fin 4) (v : Fin 4→ℝ) (k : Fin 4) : ℝ :=
  if k=i then (v i+v j)/2 else v k
def mix {I : Type} (q : Fin 4→ℝ) (a : Fin 4→V I) (s : I) := ∑ k,q k*a k s

theorem modified_moment {i j : Fin 4} (ij : i≠j) (q v : Fin 4→ℝ) :
    (∑ k,modified i j q k*midpoint i j v k)=∑ k,q k*v k := by
  have term k : modified i j q k*midpoint i j v k =
      q k*v k+((if k=i then q i*v j else 0)-(if k=j then q i*v j else 0)) := by
    by_cases h : k=i
    · subst k;simp [modified,midpoint,ij];ring
    · by_cases g : k=j
      · subst k;simp [modified,midpoint,ij.symm];ring
      · simp [modified,midpoint,h,g]
  simp_rw [term];rw [sum_add_distrib,sum_sub_distrib]
  simp only [sum_ite_eq',mem_univ,if_true,sub_self,add_zero]

theorem modified_probability {i j : Fin 4} (ij : i≠j) {q : V (Fin 4)}
    (prob : capacities q) (order : q i≤q j) : capacities (modified i j q) := by
  constructor
  · intro k;unfold modified;split_ifs <;> first | exact sub_nonneg.mpr order | positivity | exact prob.1 _ | linarith only [prob.1 i]
  · have eq:=modified_moment ij q (fun _=>1)
    have one : midpoint i j (fun _=>1)=fun _=>1 := by funext k;simp [midpoint]
    simpa [one,prob.2] using eq

variable {I : Type} [Fintype I]

def Covered (A : M I) (w : Fin 4→V I) (b : ℝ) : Prop :=
  ∀ q : V (Fin 4),capacities q → ∃ f : V I,f∈halves (mix q w) ∧ energy A f≤b

def splitVertex (i j : Fin 4) (w : Fin 4→V I) (k : Fin 4) (s : I) := midpoint i j (fun l=>w l s) k

theorem covered_split (A : M I) (w : Fin 4→V I) (b : ℝ) {i j : Fin 4} (ij : i≠j)
    (left : Covered A (splitVertex i j w) b) (right : Covered A (splitVertex j i w) b) : Covered A w b := by
  intro q prob
  have take (u v : Fin 4) (ne : u≠v) (small : q u≤q v) (sub : Covered A (splitVertex u v w) b) :
      ∃ f : V I,f∈halves (mix q w) ∧ energy A f≤b := by
    have eq : mix (modified u v q) (splitVertex u v w)=mix q w := by
      funext s;exact modified_moment ne q (fun k=>w k s)
    exact eq ▸ sub _ (modified_probability ne prob small)
  rcases le_total (q i) (q j) with h|h
  · exact take i j ij h left
  · exact take j i ij.symm h right
end
end SparseHalfSuite.ChvatalModel.Tetra
#print axioms SparseHalfSuite.ChvatalModel.Tetra.modified_moment
#print axioms SparseHalfSuite.ChvatalModel.Tetra.modified_probability
#print axioms SparseHalfSuite.ChvatalModel.Tetra.covered_split
