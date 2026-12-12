import HalfEnergy
open Finset R3Spectral
namespace SparseHalfSuite.Twins
noncomputable section
variable {ι : Type} [Fintype ι]

def codeg (A : M ι) (w : V ι) (i j : ι) := ∑ k,w k * A i k * A j k
def degreeDefect (A : M ι) (w : V ι) (D : ℝ) := ∑ i,w i*(row A w i-D)^2
def pairDefect (A : M ι) (w : V ι) (D c : ℝ) :=
  ∑ i, ∑ j,w i*w j*(1-A i j)*(codeg A w i j-c)^2*(codeg A w i j-D)^2

theorem degree_of_zero {A : M ι} {w : V ι} {D : ℝ} (pos : ∀ i,0<w i)
    (hz : degreeDefect A w D=0) (i : ι) : row A w i=D := by
  have zi := (sum_eq_zero_iff_of_nonneg
    (fun j (_ : j∈univ) => mul_nonneg (pos j).le (sq_nonneg (row A w j-D)))).mp hz i (mem_univ i)
  have := (mul_eq_zero.mp zi).resolve_left (pos i).ne'
  nlinarith only [this,sq_nonneg (row A w i-D)]

theorem pair_of_zero {A : M ι} {w : V ι} {D c : ℝ} (pos : ∀ i,0<w i)
    (cap : ∀ i j,A i j≤1) (hz : pairDefect A w D c=0) {i j : ι} (nonedge : A i j=0) :
    codeg A w i j=c ∨ codeg A w i j=D := by
  let p := fun i j=>w i*w j*(1-A i j)*(codeg A w i j-c)^2*(codeg A w i j-D)^2
  have pp i j : 0≤p i j := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pos i).le (pos j).le)
      (sub_nonneg.mpr (cap i j))) (sq_nonneg _)) (sq_nonneg _)
  have zi := (sum_eq_zero_iff_of_nonneg (fun i (_ : i∈univ) => sum_nonneg (fun j _=>pp i j))).mp hz i (mem_univ i)
  have zij := (sum_eq_zero_iff_of_nonneg (fun j (_ : j∈univ)=>pp i j)).mp zi j (mem_univ j)
  dsimp [p] at zij
  simpa [nonedge,(pos i).ne',(pos j).ne',sub_eq_zero] using zij

theorem squared_row_distance {A : M ι} (binary : ∀ i j,A i j=0 ∨ A i j=1)
    (w : V ι) (i j : ι) : (∑ k,w k*(A i k-A j k)^2) =
      row A w i+row A w j-2*codeg A w i j := by
  simp only [row,codeg,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro k _
  rcases binary i k with a|a <;> rcases binary j k with b|b <;> rw [a,b] <;> ring

theorem same_row_iff {A : M ι} {w : V ι} {D : ℝ} (pos : ∀ i,0<w i)
    (binary : ∀ i j,A i j=0 ∨ A i j=1) (reg : ∀ i,row A w i=D)
    (i j : ι) : (∀ k,A i k=A j k) ↔ codeg A w i j=D := by
  have h := squared_row_distance binary w i j
  rw [reg,reg] at h
  constructor
  · intro rows
    simp [rows] at h
    linarith
  · intro eq k
    have z : ∑ k,w k*(A i k-A j k)^2=0 := by linarith
    have zk := (sum_eq_zero_iff_of_nonneg (fun k (_ : k∈univ)=>mul_nonneg (pos k).le (sq_nonneg _))).mp z k (mem_univ k)
    have := (mul_eq_zero.mp zk).resolve_left (pos k).ne'
    nlinarith only [this,sq_nonneg (A i k-A j k)]

theorem edge_codegree {A : M ι} (hs : symm A) (tri : ∀ i j k, A i j*A j k*A k i=0)
    (w : V ι) {i j : ι} (edge : A i j=1) : codeg A w i j=0 := by
  apply sum_eq_zero
  intro k _
  have h := tri i j k
  rw [edge,one_mul,hs k i,mul_comm] at h
  rw [mul_assoc,h,mul_zero]

theorem total_codegree {A : M ι} (hs : symm A) (w : V ι) {D : ℝ}
    (reg : ∀ i,row A w i=D) (i : ι) : (∑ j,w j*codeg A w i j)=D^2 := by
  simp only [codeg,mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ k,(A i k*w k)*row A w k := by
      apply sum_congr rfl
      intro k _
      simp only [row,mul_sum]
      apply sum_congr rfl
      intro j _
      rw [hs k j];ring
    _ = _ := by simp [reg,←sum_mul,show (∑ k,A i k*w k)=D from reg i];ring

theorem common_mass {D c t : ℝ} (sep : c<D)
    (count : D^2=D*t+c*(1-D-t)) : t=(D^2-c*(1-D))/(D-c) := by
  apply (eq_div_iff (sub_ne_zero.mpr sep.ne')).mpr;linarith only [count]

theorem clebsch_parameters {t : ℝ} (count : (5/16:ℝ)^2=(5/16)*t+(1/8)*(1-5/16-t)) :
    t=1/16 ∧ (5/16)/t=5 ∧ (1/8)/t=2 := by
  have ht : t=1/16 := by linarith
  rw [ht];norm_num
end
end SparseHalfSuite.Twins
#print axioms SparseHalfSuite.Twins.degree_of_zero
#print axioms SparseHalfSuite.Twins.pair_of_zero
#print axioms SparseHalfSuite.Twins.squared_row_distance
#print axioms SparseHalfSuite.Twins.same_row_iff
#print axioms SparseHalfSuite.Twins.edge_codegree
#print axioms SparseHalfSuite.Twins.total_codegree
#print axioms SparseHalfSuite.Twins.common_mass
#print axioms SparseHalfSuite.Twins.clebsch_parameters
