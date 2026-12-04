import Main_ColoredSample
import Main_ForestRoots
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts
noncomputable section
variable {I : Type} [Fintype I]

theorem pentagon_trace (A : M I) (tf : R4Sphere.TF A) (ν : V I) (law : capacities ν)
    (a b c d e : I) (ab : A a b=1) (bc : A b c=1) (cd : A c d=1) (de : A d e=1) (ea : A e a=1) :
    row A ν a+row A ν b+row A ν c+row A ν d+row A ν e≤2 := by
  have separate (u v : I) (edge : A u v=1) (k : I) : A u k*A v k=0 := by
    have triangle := tf.triangle u v k
    rw [edge,one_mul,tf.symmetry k u,mul_comm] at triangle;exact triangle
  have point k := pentagon_pointwise (tf.entries a k) (tf.entries b k) (tf.entries c k)
    (tf.entries d k) (tf.entries e k) (by rw [separate _ _ ab,separate _ _ bc,separate _ _ cd,separate _ _ de,separate _ _ ea];norm_num)
  have pay := pentagon_average ν (A a) (A b) (A c) (A d) (A e) law point
  simpa only [row,mul_comm] using pay

theorem heavy_has_no_pentagon (A : M I) (tf : R4Sphere.TF A) (ν : V I) (law : capacities ν)
    (a b c d e : I) (ab : A a b=1) (bc : A b c=1) (cd : A c d=1) (de : A d e=1) (ea : A e a=1) :
    ¬(2/5<row A ν a ∧ 2/5<row A ν b ∧ 2/5<row A ν c ∧ 2/5<row A ν d ∧ 2/5<row A ν e) := by
  rintro ⟨h₁,h₂,h₃,h₄,h₅⟩
  linarith only [pentagon_trace A tf ν law a b c d e ab bc cd de ea,h₁,h₂,h₃,h₄,h₅]
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.pentagon_trace
#print axioms SparseHalfSuite.ColoredCuts.heavy_has_no_pentagon
