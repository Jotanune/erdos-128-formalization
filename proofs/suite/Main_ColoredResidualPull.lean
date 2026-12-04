import Main_ColoredReferenceDraw
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing DegreeReduction
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

def preShore (v : J→I) (S : Finset I):Finset J:=univ.filter fun i=>v i∈S
omit [Fintype I] [DecidableEq J] in
theorem pre_shore_mem (v : J→I) (S : Finset I) (i : J) : i∈preShore v S ↔ v i∈S:=by simp [preShore]

def pullPair (v : J→I) (p : J×J):I×I:=(v p.1,v p.2)
theorem kernel_pull (v : J→I) (A : M I) (S R : Finset I) (C D : Finset J) (B : M J)
    (hs : ∀ i,i∈C ↔ v i∈S) (hr : ∀ i,i∈D ↔ v i∈R) (he : ∀ i j,B i j=A (v i) (v j))
    (center other : Bool) (T : ℝ) (p q : J×J) :
    residualKernel B C D center other T (p,q)=residualKernel A S R center other T (pullPair v p,pullPair v q) := by
  have hc (i : J):i∈Cᶜ ↔ v i∈Sᶜ:=by simp only [mem_compl,hs]
  have pay {L : Finset J} {M : Finset I} (hh : ∀ i,i∈L ↔ v i∈M) (i : J):memberPay L i=memberPay M (v i):=by simp only [memberPay,hh]
  have pair {L P : Finset J} {M Q : Finset I} (hl : ∀ i,i∈L ↔ v i∈M) (hp : ∀ i,i∈P ↔ v i∈Q) (z : J×J):
      pairSame B L P z=pairSame A M Q (pullPair v z):=by simp only [pairSame,pullPair,hl,hp,he]
  cases center <;> cases other <;>
    simp only [residualKernel,anchorPolynomial,Bool.false_eq_true,ite_true,ite_false,Pi.add_apply,Pi.sub_apply,
      independentProduct,leading,pay hs,pay hr,pay hc,pair hs hs,pair hc hc,pair hs hr,pair hr hr,pullPair]

end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.pre_shore_mem
#print axioms SparseHalfSuite.ColoredCuts.kernel_pull
