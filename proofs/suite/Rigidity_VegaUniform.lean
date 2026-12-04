import Rigidity_VegaDistance
import Rigidity_VegaActive
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Vega
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K]

def outerSite : (Fin 3 ⊕ Fin 3) ↪ Sites K where
  toFun := Sum.elim (fun i=>Sum.inr (Sum.inl i)) (fun i=>Sum.inr (Sum.inr (Sum.inl i)))
  inj' := by rintro (a|a) (b|b) <;> simp

def sixSites (K : Type) := Finset.univ.map (outerSite (K:=K))

omit [DecidableEq K] in
theorem outer_sum (A : M K) (zone : K→Fin 3) (u : V K) (P Q : Fin 3→ℝ) (x y : ℝ)
    (law : capacities (profile u P Q x y)) :
    (∑ i∈sixSites K,(row (matrix A zone) (profile u P Q x y) i-1/3))=x+y := by
  have p (i : Fin 3) := (row_outer A zone u P Q x y i).1
  have q (i : Fin 3) := (row_outer A zone u P Q x y i).2
  have total:=law.2;rw [profile_mass,←zone_mass zone u] at total
  dsimp only [sixSites];rw [Finset.sum_map,Fintype.sum_sum_type]
  simp only [outerSite,Function.Embedding.coeFn_mk,Sum.elim_inl,Sum.elim_inr,p,q,Fin.sum_univ_three] at *
  linarith only [total]

/-- The regulator identities are the published weighted regularization data
for the finite template; flatness is tested only on capacity support. -/
theorem regularized_vega_bound (A : M K) (zone : K→Fin 3) (sy : symm A)
    (range : ∀ i j,A i j∈Set.Icc 0 1) (pure : ∀ i j,zone i=zone j → A i j=0)
    (u : V K) (P Q : Fin 3→ℝ) (x y ε : ℝ) (law : capacities (profile u P Q x y))
    (en : 0≤ε) (tiny : ε≤1/1000000) (d : ℕ) (order : 2≤d) (k : ℝ) (top : k≤9*(d:ℝ)-6)
    (Ω : V (Sites K)) (nn : ∀ i,0≤Ω i) (total : ∑ i,Ω i=3*k-1)
    (flat : ∀ i,0<profile u P Q x y i → row (matrix A zone) Ω i=k)
    (ex : ∀ i∈sixSites K,3*(d:ℝ)-4≤Ω i) (root : 0<Ω (.inr (.inr (.inr 0))))
    (low : ∀ i,0<Ω i → 1/3-ε≤row (matrix A zone) (profile u P Q x y) i)
    (high : ∀ i,0<Ω i → row (matrix A zone) (profile u P Q x y) i≤1/3+ε)
    (sparse : ∀ v,capacities v → beta A v≤1/50) :
    beta (matrix A zone) (profile u P Q x y)≤14752701683/750498000000 := by
  have d2 : (2:ℝ)≤d := by exact_mod_cast order
  have pos : 0<3*(d:ℝ)-4 := by linarith only [d2]
  obtain ⟨sym,entries⟩:=matrix_simple A sy range zone
  have six : (sixSites K).card=6 := by simp [sixSites,Fintype.card_sum]
  obtain ⟨price,reg⟩:=active_budget (matrix A zone) sym (profile u P Q x y) Ω law nn (sixSites K) six
    pos total flat ex low high (outer_sum A zone u P Q x y law)
  have ep (i : Fin 3 ⊕ Fin 3) : 0<Ω (outerSite i) := pos.trans_le (ex _ (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  obtain ⟨v,hv,paired,distance⟩:=near_paired_profile A zone pure u P Q x y ε law en
    (fun i=>low _ (ep (.inl i))) (fun i=>low _ (ep (.inr i))) (low _ root) sparse
  exact (near_third_cost sym (fun i j=>(entries i j).1) (fun i j=>(entries i j).2) law hv
    (uniform_order top en tiny reg) tiny (uniform_centre_mass d2 top en price) distance paired).1
end
end SparseHalfSuite.Graphon.Vega
#print axioms SparseHalfSuite.Graphon.Vega.outer_sum
#print axioms SparseHalfSuite.Graphon.Vega.regularized_vega_bound
