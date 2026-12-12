import ThirdBorderProfile
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Border
open Vega
noncomputable section
variable {K : Type} [Fintype K] {A : M K} {zone : K→Fin 3}
variable {u : V K} {P Q : V (Fin 3)}
variable {a b c d x y s m r : ℝ}


/-- Only incidence data of the core and the actual weighted degrees of
the extended graph occur here. Zero-weight core sites and an absent
second centre cost no degree assumptions. -/
structure Setup (A : M K) (zone : K→Fin 3) (u : V K) (P Q : V (Fin 3)) (x y : ℝ) : Prop where
  law : capacities (profile u P Q x y)
  sy : symm A
  entries : ∀ i l,A i l ∈ Set.Icc (0:ℝ) 1
  pure : ∀ i l,zone i=zone l → A i l=0
  tri : ∀ i l v,0<A i l → 0<A i v → A l v=0
  cross : ∀ j k : Fin 3,j≠k → ∃ i l,zone i=j ∧ zone l=k ∧ 0<u i ∧ 0<u l ∧ 0<A i l
  left : ∀ i,0<P i
  right : ∀ i,0<Q i
  first : 0<x
  degree : ∀ i,0<profile u P Q x y i → 1/3≤row (matrix A zone) (profile u P Q x y) i

def side (P : V (Fin 3)) (y : ℝ) := (∑ i,P i)+y
def excess (zone : K→Fin 3) (u : V K) (Q : V (Fin 3)) (x : ℝ) (i : Fin 3) :=
  zonal zone u i+side Q x-Q i-1/3
def slack (zone : K→Fin 3) (u : V K) (P Q : V (Fin 3)) (x y : ℝ) (i : Fin 3) :=
  excess zone u Q x i + excess zone u P y i

namespace Setup
variable (h : Setup A zone u P Q x y)
include h

theorem unc (v : K) : 0≤u v:=h.law.1 (.inl v)
theorem und : 0≤y:=h.law.1 (.inr (.inr (.inr 1)))
theorem centre : 1/3≤side P y := by
  have bound:=h.degree (.inr (.inr (.inr 0))) h.first
  rw [(row_centres ..).1] at bound
  exact bound

theorem other (hy : 0<y) : 1/3≤side Q x := by
  have bound:=h.degree (.inr (.inr (.inr 1))) hy
  rw [(row_centres ..).2] at bound
  exact bound

theorem core (i : K) (hi : 0<u i) :
    1/3≤row A u i+P (zone i)+Q (zone i) := by
  rw [←row_core A zone u P Q x y i]
  exact h.degree _ hi

theorem nonneg (i : Fin 3) : 0≤excess zone u Q x i ∧ 0≤excess zone u P y i := by
  have a:=h.degree (.inr (.inl i)) (h.left i)
  have b:=h.degree (.inr (.inr (.inl i))) (h.right i)
  rw [(row_outer ..).1] at a
  rw [(row_outer ..).2] at b
  dsimp only [excess,side]
  constructor <;> linarith only [a,b]

theorem sl (i : Fin 3) : 0≤slack zone u P Q x y i :=
  add_nonneg (h.nonneg i).1 (h.nonneg i).2

theorem total : (∑ i,u i)+side P y+side Q x=1 := by
  have sum:=h.law.2
  rw [profile_mass] at sum
  unfold side
  linarith only [sum]

theorem slack_sum : (∑ i,slack zone u P Q x y i) = x+y := by
  have ma:=zone_mass zone u
  have law:=h.total
  unfold slack excess side
  unfold side at law
  simp only [Fin.sum_univ_three] at ma law ⊢
  linarith only [ma,law]

theorem size : (∑ i,u i)≤1/3+x+y := by
  have ma:=zone_mass zone u
  have law:=h.total
  have centre:=h.centre
  have allp:=sum_nonneg (s:=univ) (fun i _=>(h.nonneg i).1)
  unfold excess at allp
  unfold side at allp law centre
  simp only [Fin.sum_univ_three] at ma law centre allp
  linarith only [ma,law,centre,allp,h.und]

theorem crossing {j k : Fin 3} (jk : j≠k) :
    2/3≤(∑ i,u i)+P j+P k+Q j+Q k := by
  obtain ⟨i,l,ji,kl,pi,pl,edge⟩:=h.cross j k jk
  have di:=h.core i pi
  have dl:=h.core l pl
  rw [ji] at di
  rw [kl] at dl
  have disjoint (v : K) : A i v+A l v≤1 := by
    rcases lt_or_ge 0 (A i v) with yes|no
    · rw [h.tri _ _ _ edge yes,add_zero]
      exact (h.entries _ _).2
    · exact (add_le_add no (h.entries l v).2).trans (zero_add _).le
  have costs : row A u i+row A u l≤∑ v,u v := by
    rw [row,row,←sum_add_distrib]
    apply sum_le_sum
    intro v _
    rw [←add_mul]
    exact mul_le_of_le_one_left (h.unc _) (disjoint v)
  linarith only [costs,di,dl]

theorem component {t j k : Fin 3} (choice : Choice t j k) :
    P j+Q k=1/3-zonal zone u t-excess zone u P y j-excess zone u Q x k := by
  have ma:=zone_mass zone u
  rw [three_sum choice] at ma
  dsimp only [excess]
  linarith only [ma,h.total]

theorem sum_poles {t j k : Fin 3} (choice : Choice t j k) :
    P j+P k+Q j+Q k=2/3-2*zonal zone u t-
      (slack zone u P Q x y j+slack zone u P Q x y k) := by
  unfold slack
  linarith only [h.component choice,h.component (show Choice t k j from
    ⟨choice.tk,choice.tj,choice.jk.symm⟩)]

theorem spread {t j k : Fin 3} (choice : Choice t j k) :
    |P j+Q k-(P k+Q j)|≤slack zone u P Q x y j+slack zone u P Q x y k := by
  have f:=h.component choice
  have b:=h.component (show Choice t k j from ⟨choice.tk,choice.tj,choice.jk.symm⟩)
  obtain ⟨pj,qj⟩:=h.nonneg j
  obtain ⟨pk,qk⟩:=h.nonneg k
  unfold slack
  exact abs_le.mpr ⟨by linarith only [f,b,pj,qj,pk,qk],by linarith only [f,b,pj,qj,pk,qk]⟩

theorem extend {t j k : Fin 3} (choice : Choice t j k)
    (test : Test (zonal zone u t) (slack zone u P Q x y j+slack zone u P Q x y k)
      (P j) (P k) (Q j) (Q k)) :
    beta (matrix A zone) (profile u P Q x y)<1/50 := by
  have slacks:=h.slack_sum
  rw [three_sum choice] at slacks
  have room : 1/2-zonal zone u t≤P j+P k+Q j+Q k+x+y := by
    linarith only [slacks,h.sl t,h.crossing choice.jk,h.sum_poles choice,h.size]
  exact realize h.pure h.law choice (selection test (add_nonneg (h.sl _) (h.sl _))
    (h.sum_poles choice) (h.spread choice) (h.left _) (h.left _) (h.right _) (h.right _)
    h.first.le h.und room)
end Setup

end
end SparseHalfSuite.Graphon.Third.Border
#print axioms SparseHalfSuite.Graphon.Third.Border.Setup.centre
#print axioms SparseHalfSuite.Graphon.Third.Border.Setup.other
#print axioms SparseHalfSuite.Graphon.Third.Border.Setup.core
#print axioms SparseHalfSuite.Graphon.Third.Border.Setup.nonneg
#print axioms SparseHalfSuite.Graphon.Third.Border.Setup.total
#print axioms SparseHalfSuite.Graphon.Third.Border.Setup.slack_sum
#print axioms SparseHalfSuite.Graphon.Third.Border.Setup.size
#print axioms SparseHalfSuite.Graphon.Third.Border.Setup.crossing
#print axioms SparseHalfSuite.Graphon.Third.Border.Setup.component
#print axioms SparseHalfSuite.Graphon.Third.Border.Setup.sum_poles
#print axioms SparseHalfSuite.Graphon.Third.Border.Setup.spread
#print axioms SparseHalfSuite.Graphon.Third.Border.Setup.extend
