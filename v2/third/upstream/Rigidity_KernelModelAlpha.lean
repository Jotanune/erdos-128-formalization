import Rigidity_KernelIndependence
import Rigidity_RestoreModels

open MeasureTheory Set Filter Finset R3Spectral
namespace SparseHalfSuite.Graphon
open FiniteCheck
noncomputable section
variable {X : Type} [MeasurableSpace X] {n : ℕ}

def kernelAlpha (μ : Measure X) (W : X × X → ℝ) :=
  sSup (μ.real '' {S | stableSet μ W S})

theorem model_alpha (μ : Measure X) [IsFiniteMeasure μ] (c : X → Fin n) (hc : Measurable c)
    (masses : partMass μ c = Regular.uniform (Fin n)) (adj : Fin n → Fin n → Bool)
    {W : X × X → ℝ} (eq : W =ᵐ[μ.prod μ] fun p => realMatrix adj (c p.1) (c p.2))
    (k : ℕ) (upper : ∀ J : Finset (Fin n), (∀ i ∈ J, ∀ j ∈ J, adj i j = false) → J.card ≤ k)
    (J : Finset (Fin n)) (hl : ∀ i ∈ J, ∀ j ∈ J, adj i j = false) (size : J.card = k) :
    kernelAlpha μ W = (k:ℝ)/n := by
  have hb (i : Fin n) : MeasurableSet (block c i) := hc (measurableSet_singleton i)
  have weighted (K : Finset (Fin n)) : ∑ i ∈ K, partMass μ c i = (K.card:ℝ)/n := by
    simp [masses,Regular.uniform,Regular.orderR,div_eq_mul_inv]
  have hi {S} (ind : stableSet μ W S) : μ.real S ≤ (k:ℝ)/n := by
    apply independent_size μ c hb eq _ ind
    intro K hK
    rw [weighted]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast upper K (fun i a j b => by
      have h := hK i a j b
      cases v : adj i j <;> simp_all [realMatrix])
  have indJ : ∀ i ∈ J, ∀ j ∈ J, realMatrix adj i j = 0 := fun i a j b => by simp [realMatrix,hl i a j b]
  obtain ⟨S,ind,h⟩ := lift_independent μ c hb eq J indJ
  rw [weighted,size] at h
  have mem : (k:ℝ)/n ∈ μ.real '' {D | stableSet μ W D} := ⟨_,ind,h⟩
  have greatest : IsGreatest (μ.real '' {D | stableSet μ W D}) ((k:ℝ)/n) :=
    ⟨mem, fun _ ⟨_,hD,e⟩ => e ▸ hi hD⟩
  exact greatest.csSup_eq

set_option maxRecDepth 8192 in
theorem pentagon_independent_number :
    ∀ S : Finset (Fin 5), (∀ i ∈ S, ∀ j ∈ S, Pentagon.adjacent i j = false) → S.card ≤ 2 := by decide

theorem petersen_independent_number :
    ∀ S : Finset (Fin 10), (∀ i ∈ S, ∀ j ∈ S, Petersen.adjacent i j = false) → S.card ≤ 4 := by
  intro S stable
  let k := fun i : Fin 10 => if i ∈ S then 1 else 0
  have pair (i j) (edge : Petersen.adjacent i j = true) : k i + k j ≤ 1 := by
    by_cases a : i ∈ S <;> by_cases b : j ∈ S <;> simp [k,a,b]
    exact Bool.noConfusion (edge.symm.trans (stable i a j b))
  have cycle (a b c d e : Fin 10) (ab : Petersen.adjacent a b = true)
      (bc : Petersen.adjacent b c = true) (cd : Petersen.adjacent c d = true)
      (de : Petersen.adjacent d e = true) (ea : Petersen.adjacent e a = true) :
      k a+k b+k c+k d+k e ≤ 2 := by
    have h₁ := pair _ _ ab
    have h₂ := pair _ _ bc
    have h₃ := pair _ _ cd
    have h₄ := pair _ _ de
    have h₅ := pair _ _ ea
    omega
  have first := cycle 0 7 3 4 9 (by decide) (by decide) (by decide) (by decide) (by decide)
  have second := cycle 1 5 8 2 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have total : ∑ i, k i = S.card := by simp [k]
  have expand : ∑ i, k i = k 0+k 1+k 2+k 3+k 4+k 5+k 6+k 7+k 8+k 9 := by
    simp [Fin.sum_univ_succ,Nat.add_assoc]
  omega

theorem pentagon_equality (μ : Measure X) [IsFiniteMeasure μ] (c : X → Fin 5) (hc : Measurable c)
    (masses : partMass μ c = Regular.uniform (Fin 5)) {W : X × X → ℝ}
    (eq : W =ᵐ[μ.prod μ] fun p => realMatrix Pentagon.adjacent (c p.1) (c p.2)) :
    kernelAlpha μ W = 2/5 ∧ kernelBeta μ W = 1/50 := by
  refine ⟨?_,balanced_pentagon μ c hc masses eq⟩
  simpa using model_alpha μ c hc masses Pentagon.adjacent eq 2 pentagon_independent_number
    {0,2} (by decide) (by decide)

theorem petersen_equality (μ : Measure X) [IsFiniteMeasure μ] (c : X → Fin 10) (hc : Measurable c)
    (masses : partMass μ c = Regular.uniform (Fin 10)) {W : X × X → ℝ}
    (eq : W =ᵐ[μ.prod μ] fun p => realMatrix Petersen.adjacent (c p.1) (c p.2)) :
    kernelAlpha μ W = 2/5 ∧ kernelBeta μ W = 1/50 := by
  refine ⟨?_,balanced_petersen μ c hc masses eq⟩
  have h := model_alpha μ c hc masses Petersen.adjacent eq 4 petersen_independent_number
    {0,1,2,3} (by decide) (by decide)
  norm_num at h ⊢
  linarith

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.model_alpha
#print axioms SparseHalfSuite.Graphon.pentagon_independent_number
#print axioms SparseHalfSuite.Graphon.petersen_independent_number
#print axioms SparseHalfSuite.Graphon.pentagon_equality
#print axioms SparseHalfSuite.Graphon.petersen_equality

