import Rigidity_SupportTransport
open Finset R3Spectral
namespace SparseHalfSuite.ChvatalModel.Supports
open Minimum
noncomputable section

/-- A bound on the labelled induced graph transfers to the same support
inside the twenty-pattern graph, including rows of zero ambient mass. -/
theorem labelled_bound {n m : ℕ} (e : Fin n→Fin 20) (E : Fin n→Fin n→Bool)
    (inj : Function.Injective e) (img : ∀ j,j∈active m ↔ ∃ k,e k=j)
    (same : ∀ i j,E i j=graph (e i) (e j)) {b : ℝ}
    (known : ∀ w : V (Fin n),capacities w → (∀ i,1/3≤row (massMatrix E) w i) →
      beta (massMatrix E) w≤b) : OrbitBound m b := by
  intro w law
  let v:=w∘e
  let A:=massMatrix graph
  have back : push e v=w := by
    funext j
    by_cases h : j∈active m
    · obtain ⟨k,rfl⟩:=(img j).mp h
      have one (i : Fin n) : e i=e k ↔ i=k := inj.eq_iff
      simp only [push,one,sum_ite_eq',mem_univ,if_true];rfl
    · have zero:=le_antisymm (le_of_not_gt (fun z=>h ((law.2.1 j).mpr z))) (law.1.1 j)
      have none (i : Fin n) : e i≠j:=fun eq=>h ((img j).mpr ⟨i,eq⟩)
      simp [push,none,zero]
  have sum:=push_mass e v;rw [back,law.1.2] at sum
  have cap : capacities v:=⟨fun i=>law.1.1 _,sum.symm⟩
  have ident : massMatrix E=(fun i j=>A (e i) (e j)) := by
    funext i j;unfold massMatrix;rw [same];rfl
  have low (i : Fin n) : 1/3≤row (massMatrix E) v i := by
    have bill:=push_test e v (A (e i));rw [back] at bill
    have sameRow : row A w (e i)=row (massMatrix E) v i := by
      rw [ident];simpa only [row,mul_comm] using bill
    exact sameRow ▸ law.2.2 (e i) ((img _).mpr ⟨i,rfl⟩)
  have cost:=known v cap low
  rw [ident,ParityModel.complete_pullback e A cap,back] at cost;exact cost

theorem regulator_forces_degrees {n : ℕ} (A : M (Fin n)) (sy : symm A)
    (u : V (Fin n)) (up : ∀ i,0<u i) (us : ∑ i,u i=1) (flat : ∀ i,row A u i=1/3)
    {w : V (Fin n)} (hw : capacities w) (low : ∀ i,1/3≤row A w i) : ∀ i,row A w i=1/3 := by
  have sw:=form_symm sy u w
  change (∑ i,u i*row A w i)=∑ j,w j*row A u j at sw
  simp_rw [flat] at sw;rw [←sum_mul,hw.2,one_mul] at sw
  have sum : (∑ i,u i*(row A w i-1/3))=0 := by
    simp_rw [mul_sub];rw [sum_sub_distrib,sw,←sum_mul,us,one_mul,sub_self]
  have zero:=(sum_eq_zero_iff_of_nonneg (fun i (_ : i∈univ)=>mul_nonneg (up i).le (sub_nonneg.mpr (low i)))).mp sum
  intro i;exact sub_eq_zero.mp ((mul_eq_zero.mp (zero i (mem_univ i))).resolve_left (up i).ne')

end
end SparseHalfSuite.ChvatalModel.Supports
#print axioms SparseHalfSuite.ChvatalModel.Supports.labelled_bound
#print axioms SparseHalfSuite.ChvatalModel.Supports.regulator_forces_degrees
