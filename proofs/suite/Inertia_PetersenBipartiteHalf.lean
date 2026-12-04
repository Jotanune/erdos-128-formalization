import Inertia_PetersenTwoRoots
import Inertia_PieceShoreMass
import Inertia_PieceCentering
open Finset R3Spectral
namespace SparseHalfSuite.PetersenPieces
open FiniteCheck Cuts PentagonGluing
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- On a bipartite quotient the two-root construction produces an actual
five-site half on every piece. The input from the local census is per panel. -/
theorem bipartite_physical_selection (A : M ((I⊕J)×Fin 10)) (sy : symm A)
    (diag : ∀ i s t,A (i,s) (i,t)=realMatrix Petersen.adjacent s t)
    (left : ∀ (i k : I),i≠k → ∀ s t,A (Sum.inl i,s) (Sum.inl k,t)=0)
    (right : ∀ (j k : J),j≠k → ∀ s t,A (Sum.inr j,s) (Sum.inr k,t)=0)
    (C : I→J→M (Fin 10)) (cross : ∀ i j s t,C i j s t=A (Sum.inl i,s) (Sum.inr j,t))
    (p : V I) (q : V J) (pn : ∀ i,0≤p i) (qn : ∀ j,0≤q j)
    (r : I) (b : J) (maxP : ∀ i,p i≤p r) (maxQ : ∀ j,q j≤q b)
    (respL : ∀ j,OptimalResponses (C r j)) (respR : ∀ i,OptimalResponses (transposePanel (C i b)))
    (cols : ∀ i j,∃ d : ℝ,d≤3 ∧ ∀ t,(∑ s,C i j s t)=d)
    (rows : ∀ i j,∃ d : ℝ,d≤3 ∧ ∀ s,(∑ t,C i j s t)=d)
    (total : (∑ i,p i)+(∑ j,q j)=1) (big : 1/2≤∑ i,p i) (up : (∑ i,p i)≤7/11)
    (g₁ : 8*p r≤7*(∑ j,q j)) (g₂ : 8*q b≤7*(∑ i,p i)) :
    ∃ g : (I⊕J)→V (Fin 10), (∀ i,Five (g i)) ∧
        energy A (pieceDraw (Sum.elim p q) g)≤1/50 := by
  let a := ∑ i,p i
  let d := ∑ j,q j
  have ap : 0<a := (by norm_num : (0:ℝ)<1/2).trans_le big
  have dp : 0<d := by dsimp [d];linarith only [total,up]
  let u := p r/a
  let v := q b/d
  obtain ⟨pick,take,bill⟩ := two_root_cross C p q pn qn r b respL respR cols rows ap dp
  let g := Sum.elim (fun i=>hand (pick i)) (fun j=>hand (take j))
  refine ⟨g,?_,?_⟩
  · intro i;cases i <;> exact hand_five _
  have boundP := shore_moment p pn univ (mem_univ r) (fun i _=>maxP i) ap
  have boundQ := shore_moment q qn univ (mem_univ b) (fun j _=>maxQ j) dp
  change (∑ i,p i^2)≤a^2*PieceCover.momentUnit u at boundP
  change (∑ j,q j^2)≤d^2*PieceCover.momentUnit v at boundQ
  have rp : a*u=p r := by dsimp [u];field_simp
  have bq : d*v=q b := by dsimp [v];field_simp
  have dEq : 1-a=d := by change 1-(∑ i,p i)=∑ j,q j;linarith only [total]
  have uu : u≤1 := (div_le_one ap).mpr (single_le_sum (fun i _=>pn i) (mem_univ r))
  have vv : v≤1 := (div_le_one dp).mpr (single_le_sum (fun j _=>qn j) (mem_univ b))
  have budget := PieceCover.petersen_interface (a:=a) (u:=u) (v:=v) big up
    (div_nonneg (pn r) ap.le) uu (div_nonneg (qn b) dp.le) vv
    (by rw [dEq,mul_assoc,rp];exact g₁) (by rw [dEq,mul_assoc,bq];exact g₂)
  rw [dEq] at budget
  have actual := bipartite_hand_bill A sy diag left right p q pick take
  have same i j : (fun s t=>A (Sum.inl i,s) (Sum.inr j,t))=C i j := funext fun s=>funext fun t=>(cross i j s t).symm
  dsimp only at actual;simp_rw [same] at actual
  change 100*energy A (pieceDraw (Sum.elim p q) g)=_ at actual
  change _≤a*d*(15/2-33/10*max u v) at bill
  linarith only [boundP,boundQ,bill,actual,budget]
end
end SparseHalfSuite.PetersenPieces
#print axioms SparseHalfSuite.PetersenPieces.bipartite_physical_selection
