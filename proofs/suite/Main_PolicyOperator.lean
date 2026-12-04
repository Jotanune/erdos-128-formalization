import Main_SpectralProjection
open Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section
variable {I : Type} [Fintype I]

def metric (d u v : V I) := ∑ i,u i*v i/d i
def image (A : M I) (v : V I) (i : I) := ∑ j,A i j*v j
def weightedMean (d h : V I) := (∑ i,d i*h i)/(∑ i,d i)
def constrained (A : M I) (d v : V I) (i : I) := d i*(image A v i-weightedMean d (image A v))
def fullMode (A : M I) (w D v : V I) (i : I) := w i*image A v i+D i*v i

theorem constrained_tangent (A : M I) (d v : V I) (total : (∑ i,d i)≠0) :
    (∑ i,constrained A d v i)=0 := by
  simp only [constrained,mul_sub,sum_sub_distrib,←sum_mul,weightedMean]
  field_simp

theorem metric_constrained (A : M I) (d u v : V I) (pos : ∀ i,0<d i) (tangent : (∑ i,u i)=0) :
    metric d u (constrained A d v)=∑ i,u i*image A v i := by
  have item i : u i*constrained A d v i/d i=u i*image A v i-u i*weightedMean d (image A v) := by
    unfold constrained;field_simp [(pos i).ne'];ring
  simp only [metric,item,sum_sub_distrib,←sum_mul,tangent,zero_mul,sub_zero]

theorem symmetric_image (A : M I) (sy : ∀ i j,A i j=A j i) (u v : V I) :
    (∑ i,u i*image A v i)=∑ i,v i*image A u i := by
  unfold image;simp only [mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _
  rw [sy j i];ring

theorem constrained_symmetric (A : M I) (sy : ∀ i j,A i j=A j i) (d u v : V I) (pos : ∀ i,0<d i)
    (hu : (∑ i,u i)=0) (hv : (∑ i,v i)=0) :
    metric d u (constrained A d v)=metric d v (constrained A d u) := by
  rw [metric_constrained _ _ _ _ pos hu,metric_constrained _ _ _ _ pos hv]
  exact symmetric_image _ sy _ _

theorem metric_fullMode (A : M I) (w D u v : V I) (pos : ∀ i,0<w i) :
    metric w u (fullMode A w D v)=(∑ i,u i*image A v i)+(∑ i,(D i/w i)*(u i*v i)) := by
  rw [←sum_add_distrib];apply sum_congr rfl;intro i _
  unfold fullMode;field_simp [(pos i).ne'];ring

theorem full_symmetric (A : M I) (sy : ∀ i j,A i j=A j i) (w D u v : V I) (pos : ∀ i,0<w i) :
    metric w u (fullMode A w D v)=metric w v (fullMode A w D u) := by
  rw [metric_fullMode _ _ _ _ _ pos,metric_fullMode _ _ _ _ _ pos,symmetric_image _ sy u v]
  congr 1;apply sum_congr rfl;intro i _;ring

/-- Subtracting the weighted mean in the final, full-mode output returns to the
physical mass hyperplane on the active sites, whose total capacity need not be one. -/
theorem full_tangent (w v : V I) (total : (∑ i,w i)≠0) :
    (∑ i,(v i-w i*((∑ j,v j)/(∑ j,w j))))=0 := by
  rw [sum_sub_distrib,←sum_mul];field_simp
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.constrained_tangent
#print axioms SparseHalfSuite.ReplayBounds.metric_constrained
#print axioms SparseHalfSuite.ReplayBounds.symmetric_image
#print axioms SparseHalfSuite.ReplayBounds.constrained_symmetric
#print axioms SparseHalfSuite.ReplayBounds.metric_fullMode
#print axioms SparseHalfSuite.ReplayBounds.full_symmetric
#print axioms SparseHalfSuite.ReplayBounds.full_tangent

