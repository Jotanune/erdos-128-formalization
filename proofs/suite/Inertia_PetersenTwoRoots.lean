import Inertia_PetersenRootDraw
open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
open FiniteCheck Cuts
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def transposePanel (C : M (Fin 10)) (s t : Fin 10) := C t s

theorem interface_transpose (C : M (Fin 10)) (u v : V (Fin 10)) :
    interfaceCost (transposePanel C) v u=interfaceCost C u v := by
  unfold interfaceCost transposePanel;rw [sum_comm]
  apply sum_congr rfl;intro s _;apply sum_congr rfl;intro t _;ring

/-- Try both root sides with the same physical incidence matrices. The larger
relative mass gives the maximum of the two discounts. -/
theorem two_root_cross (C : I→J→M (Fin 10)) (p : V I) (q : V J)
    (pn : ∀ i,0≤p i) (qn : ∀ j,0≤q j) (r : I) (b : J)
    (respL : ∀ j,OptimalResponses (C r j)) (respR : ∀ i,OptimalResponses (transposePanel (C i b)))
    (cols : ∀ i j,∃ d : ℝ,d≤3 ∧ ∀ t,(∑ s,C i j s t)=d)
    (rows : ∀ i j,∃ d : ℝ,d≤3 ∧ ∀ s,(∑ t,C i j s t)=d)
    (posP : 0<∑ i,p i) (posQ : 0<∑ j,q j) :
    let a := ∑ i,p i
    let d := ∑ j,q j
    ∃ (u : I→Fin 60) (v : J→Fin 60),
    (∑ i,∑ j,p i*q j*interfaceCost (C i j) (hand (u i)) (hand (v j))) ≤
       a*d*(15/2-(33/10)*max (p r/a) (q b/d)) := by
  intro a d
  by_cases side : q b/d≤p r/a
  · obtain ⟨u,v,cost⟩ := rooted_bipartite_cross C p q pn qn r respL cols
    refine ⟨u,v,cost.trans_eq ?_⟩;rw [max_eq_left side]
    change (15/2*a-33/10*p r)*d=_
    field_simp [show a≠0 from posP.ne'];ring
  · let CT j i := transposePanel (C i j)
    obtain ⟨v,u,cost⟩ := rooted_bipartite_cross CT q p qn pn b respR (fun j i=>rows i j)
    rw [sum_comm] at cost
    have swap i j : q j*p i*interfaceCost (CT j i) (hand (v j)) (hand (u i))=
        p i*q j*interfaceCost (C i j) (hand (u i)) (hand (v j)) := by dsimp [CT];rw [interface_transpose,mul_comm (q j)]
    simp_rw [swap] at cost
    refine ⟨u,v,cost.trans_eq ?_⟩;rw [max_eq_right (le_of_not_ge side)]
    change (15/2*d-33/10*q b)*a=_
    field_simp [show d≠0 from posQ.ne'];ring
end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.interface_transpose
#print axioms SparseHalfSuite.PetersenPieces.two_root_cross
