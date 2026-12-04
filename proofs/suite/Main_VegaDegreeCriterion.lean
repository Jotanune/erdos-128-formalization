import Main_VegaDegreeTransfer

open Finset R3Spectral
namespace SparseHalfSuite.VegaDegree
open Cuts FiniteCheck Regular

def ProperBlowup {n h : ℕ} (a : Adj n) (target : M (Fin h)) : Prop :=
  ∃ φ : Fin n → Fin h, Function.Surjective φ ∧ ∀ i j, realMatrix a i j = target (φ i) (φ j)

noncomputable def andrasfaiMatrix (d : ℕ) : M (Fin (3*d-1)) :=
  realMatrix (fun i j => andrasfai d i j)

noncomputable def vegaMatrix (d : ℕ) (mu nu : Bool) : M (Fin (templateOrder d mu nu)) :=
  fun i j=> (vegaAdj d mu nu i j:ℝ)

def parameter (d : ℕ) (mu nu : Bool) : ℕ := 9*d-6-mu.toNat-nu.toNat

/-- The classification of maximal triangle-free graphs of minimum degree >n/3. -/
def MaximalClassification : Prop :=
  ∀ (n : ℕ) (a : Adj n), 0<n → Maximal TriangleFree a → (∀ i,n<3*degree a i) →
    (∃ d : ℕ,1≤d ∧ ProperBlowup a (andrasfaiMatrix d)) ∨
    (∃ (d : ℕ) (mu nu : Bool),2≤d ∧ ProperBlowup a (vegaMatrix d mu nu))

/-- The regular integral vectors on the precisely labelled Vega graphs. -/
def VegaRegularizers : Prop :=
  ∀ (d : ℕ) (mu nu : Bool), 2≤d →
  ∃ Ω : Fin (templateOrder d mu nu) → ℕ, (∀ i, 0<Ω i) ∧
    (∀ i, row (vegaMatrix d mu nu) (fun j => (Ω j:ℝ)) i = (parameter d mu nu:ℝ)) ∧
    (∑ i, (Ω i:ℝ)) = 3*(parameter d mu nu:ℝ)-1

/-- The published sparse-half bound on graphs homomorphic to an Andrásfai graph. -/
def AndrasfaiSparse : Prop :=
  ∀ (n d : ℕ) (a : Adj n), 1≤d → TriangleFree a →
  (∃ φ : Fin n → Fin (3*d-1), ∀ i j, realMatrix a i j ≤ andrasfaiMatrix d (φ i) (φ j)) →
  SparseSubset a

theorem minimum_degree_sparse (classification : MaximalClassification)
    (weights : VegaRegularizers) (andrasfai_bound : AndrasfaiSparse)
    {n : ℕ} (a : Adj n) (graph : TriangleFree a) (floor : ∀ i,13*n≤38*degree a i) : SparseSubset a := by
  classical
  cases n with
  | zero =>
    exact ⟨∅,rfl,by simp [twiceSpanned,bill]⟩
  | succ n =>
    obtain ⟨c,sub,maximal⟩:=Finite.exists_le_maximal graph
    have old : TriangleFree c := maximal.1
    have d0 i : 13*(n+1)≤38*degree c i :=
      (floor i).trans (Nat.mul_le_mul_left 38 (degree_mono sub i))
    have above i : n+1<3*degree c i := by have := d0 i;omega
    apply sparse_subgraph sub
    rcases classification (n+1) c (by omega) maximal above with ⟨d,pos,φ,_,exactCopy⟩ | ⟨d,mu,nu,dt,φ,onto,exactCopy⟩
    · exact andrasfai_bound (n+1) d c pos old ⟨φ, fun i j => (exactCopy i j).le⟩
    · let w := push φ (uniform (Fin (n+1)))
      have law : capacities w := push_capacity φ uniform_capacity
      have deg := projected_floor φ onto (vegaMatrix d mu nu) (fun i j=>(exactCopy i j).le) d0
      by_cases small : d=2
      · subst d
        obtain ⟨F,half,cost⟩:=parameter_two mu nu w law deg
        obtain ⟨f,physical,_,bound⟩:=lift_half φ (fun i j => (exactCopy i j).le) uniform_capacity half
        exact round_uniform c old.symmetric old.loopless ((beta_le uniform_capacity physical).trans (bound.trans cost))
      · have kp : 19 ≤ parameter d mu nu := by
          cases mu <;> cases nu <;> simp [parameter,Bool.toNat] <;> omega
        obtain ⟨Ω,_,reg,total⟩:=weights d mu nu dt
        exact False.elim (larger_template_excluded (vegaMatrix d mu nu) (template_symmetric d mu nu)
          w (fun i=>(Ω i:ℝ)) law (fun _=>Nat.cast_nonneg _) (by exact_mod_cast kp) reg total deg)

end SparseHalfSuite.VegaDegree
#print axioms SparseHalfSuite.VegaDegree.minimum_degree_sparse
