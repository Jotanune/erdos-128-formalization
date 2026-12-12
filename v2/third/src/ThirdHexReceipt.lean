import ThirdHexTable
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Six
open Minimum PathStructure DegreeReduction Hexagon
noncomputable section
variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
variable {w : V I} {t : Fin 6→I} {φ : I→Fin 9}


theorem reindex (k : Fin 3) (φ : I→Fin 9) (w : V I) (j : Fin 9) :
    push (label k ∘ φ) w (label k j)=push φ w j := by
  apply sum_congr rfl
  intro i _
  exact if_congr ⟨injective k _ j,congrArg (label k)⟩ rfl rfl

namespace Ground
variable (h : Ground E w t φ)
include h

theorem upper (k : Fin 3) (alone : ∀ l,l≠k → ¬RealEdge E φ l) (x y : I) :
    matrixOf E x y≤overlay ((label k ∘ φ) x) ((label k ∘ φ) y) := by
  by_cases e : E x y
  · have ok : label k (φ y)∈available (label k (φ x)) := by
      by_contra miss
      obtain ⟨l,off,⟨a,b⟩|⟨a,b⟩⟩:=excluded k _ _ (h.atlas.edge _ _ e) miss
      · exact alone _ off ⟨⟨x,a⟩,⟨y,b⟩,e⟩
      · exact alone _ off ⟨⟨y,b⟩,⟨x,a⟩,h.sy e⟩
    simp [matrixOf,e,overlay,ok]
  · simp [matrixOf,e,overlay]
    split <;> norm_num

theorem realize (k : Fin 3) (alone : ∀ l,l≠k → ¬RealEdge E φ l)
    (bought : Purchase (wing φ w k) (wing φ w (k+1)) (wing φ w (k+2)) (hub φ w k)) :
    beta (matrixOf E) w<1/50 := by
  let p:=push (label k ∘ φ) w
  have law:=push_capacity (label k ∘ φ) h.law
  obtain ⟨a,b,c,d⟩:=order k
  have on : p 0=wing φ w k:=by rw [←a];exact reindex k φ w _
  have top : p 6=hub φ w k:=by rw [←b];exact reindex k φ w _
  have one (i) (hi : i=1 ∨ i=4) : p i=wing φ w (k+1) := by
    obtain ⟨s,rfl⟩:=c i hi
    exact (reindex k φ w _).trans (h.pair_mass _ _)
  have two (i) (hi : i=2 ∨ i=5) : p i=wing φ w (k+2) := by
    obtain ⟨s,rfl⟩:=d i hi
    exact (reindex k φ w _).trans (h.pair_mass _ _)
  obtain ⟨x,y,z,hx,hy,hz,total,paid⟩:=bought
  let r:=hub φ w k
  have fits : hand x y z r∈halves p := by
    constructor
    · intro i
      fin_cases i
      · exact ⟨hx.1,hx.2.trans_eq on.symm⟩
      · exact ⟨hy.1,hy.2.trans_eq (one 1 (Or.inl rfl)).symm⟩
      · exact ⟨hz.1,hz.2.trans_eq (two 2 (Or.inl rfl)).symm⟩
      · exact ⟨le_rfl,law.1 3⟩
      · exact ⟨hy.1,hy.2.trans_eq (one 4 (Or.inr rfl)).symm⟩
      · exact ⟨hz.1,hz.2.trans_eq (two 5 (Or.inr rfl)).symm⟩
      · exact ⟨(law.1 6).trans_eq top,top.ge⟩
      · exact ⟨le_rfl,law.1 7⟩
      · exact ⟨le_rfl,law.1 8⟩
    · have eq:=charge x y z r (fun _=>1)
      simp only [mul_one] at eq
      unfold r at eq ⊢
      linarith only [eq,total]
  have claim:=hom_bound (label k ∘ φ) (H:=overlay) (h.upper _ alone) h.law
  apply (claim.trans (beta_le law fits)).trans_lt
  rw [cost]
  exact paid

theorem single_bound (k : Fin 3) (alone : ∀ l,l≠k → ¬RealEdge E φ l)
    {z : I} (hz : φ z=core k) (live : RealEdge E φ k) :
    gap E φ w k z≤7/150 ∨ beta (matrixOf E) w<1/50 := by
  rcases le_or_gt (gap E φ w k z) 0 with a|b
  · exact Or.inl (by linarith only [a])
  exact (h.single k hz live b).imp_right (h.realize k alone)
end Ground

end
end SparseHalfSuite.Graphon.Third.Six
#print axioms SparseHalfSuite.Graphon.Third.Six.reindex
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.upper
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.realize
#print axioms SparseHalfSuite.Graphon.Third.Six.Ground.single_bound
