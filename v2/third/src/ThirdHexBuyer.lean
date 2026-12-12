import ThirdHexTwo
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Six
open Minimum PathStructure DegreeReduction Hexagon
noncomputable section
variable {I : Type} [Fintype I] {E : I→I→Prop} [DecidableRel E]
variable {w : V I} {t : Fin 6→I} {φ : I→Fin 9}


/-- Buy the active hub and three further amounts.  The first is drawn
from one active flank.  The next two are the purchases from each
flank of the two inactive opposite pairs. -/
def Purchase (a b c r : ℝ) :=
  ∃ x y z : ℝ,x∈Set.Icc 0 a ∧ y∈Set.Icc 0 b ∧ z∈Set.Icc 0 c ∧
    r+x+2*y+2*z=1/2 ∧ 2*y*z+x*(y+z+r)<1/50

theorem ordered_purchase {a b c r u v : ℝ} (apos : 0≤a) (bpos : 0≤b) (cpos : 0≤c)
    (aform : 2*a=1/3+r-u-v) (mass : b+c=1/3-r)
    (diff : b-c=u-v) (heavy : r≤u) (size : u+v<1/3)
    (top : c≤b) (big : 7/75<r) : Purchase a b c r := by
  rcases le_or_gt (1/6) r with h|h
  · have d : 0≤2*r-1/3:=by linarith
    have d' : 2*r-1/3≤b-c:=by linarith
    have cap : (2*r-1/3)^2≤(b-c)^2:=pow_le_pow_left₀ d d' _
    have cost : 2*b*c+(r-1/6)*(b+c+r)=(r^2-(b-c)^2)/2:=by
      rw [show c=1/3-r-b from by linarith]
      ring
    refine ⟨r-1/6,b,c,⟨by linarith,by linarith⟩,⟨bpos,le_rfl⟩,⟨cpos,le_rfl⟩,
      by linarith,?_⟩
    rw [cost]
    nlinarith only [cap,sq_nonneg (r-2/9)]
  rcases le_or_gt (1/2) (r+2*b) with trim|fill
  · refine ⟨0,(1/2-r)/2,0,⟨le_rfl,apos⟩,⟨by linarith,by linarith⟩,
      ⟨le_rfl,cpos⟩,by ring,by norm_num⟩
  · let z:=(1/2-r-2*b)/2
    have paid : 2*b*z≤(1-3*r)/36 := by
      have nz:=mul_nonneg (sub_nonneg.mpr (le_of_lt h)) (sub_nonneg.mpr top)
      have gives : 2*b*z=(1/3-r+(b-c))*(1/6-(b-c))/2:=by
        unfold z
        rw [show c=1/3-r-b from by linarith]
        ring
      rw [gives]
      nlinarith only [nz,sq_nonneg (b-c)]
    refine ⟨0,b,z,⟨le_rfl,apos⟩,⟨bpos,le_rfl⟩,⟨by unfold z;linarith,by unfold z;linarith⟩,
      by unfold z;ring,?_⟩
    linarith only [paid,big]

theorem purchase {a b c r u v : ℝ} (apos : 0≤a) (bpos : 0≤b) (cpos : 0≤c)
    (aform : 2*a=1/3+r-u-v) (mass : b+c=1/3-r)
    (diff : b-c=u-v) (heavy : r≤u ∨ r≤v) (size : u+v<1/3)
    (big : 7/75<r) : Purchase a b c r := by
  rcases le_total c b with x|x
  · exact ordered_purchase apos bpos cpos aform mass diff (heavy.elim id fun e=>by linarith)
      size x big
  obtain ⟨l,m,n,hl,hm,hn,total,paid⟩:=ordered_purchase (r:=r) (u:=v) (v:=u)
    apos cpos bpos (by linarith) (by linarith) (by linarith)
    (heavy.elim (fun e=>by linarith) id) (by linarith) x big
  exact ⟨l,n,m,hl,hn,hm,by linarith only [total],by linarith only [paid]⟩

end
end SparseHalfSuite.Graphon.Third.Six
#print axioms SparseHalfSuite.Graphon.Third.Six.ordered_purchase
#print axioms SparseHalfSuite.Graphon.Third.Six.purchase
