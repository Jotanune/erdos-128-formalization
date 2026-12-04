import Main_ForestNeighbourLedger
import Main_ForestOuterLedger
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction FiniteRows
noncomputable section

def NeighbourOuter (T x z i L : ℝ) : Prop :=
  let y:=1-x
  let j:=shoreJ T x z
  let μ:=j/y^2
  let r:=2*μ
  let p:=1/(2*y)
  let q:=1-p
  let h:=x/y
  let k:=4*T
  let s:=(μ-k*p^2)/q
  let t:=((T-(i-j))/y^2)/q
  let C:=(h*L+μ-t-k*p^2)/p
  ∃ n J : ℝ, 0≤n ∧ n≤q ∧ (4+k)*n^2+(4*(r-q)-(s-2*k*p))*n≤r*(s-r) ∧
    0≤J ∧ h*J≤r*(h/2-t)+C*n-k*n^2 ∧ 0<1-L ∧
    (μ-q*max q (h-t)≤J/(1-L) ∨ t-h*L≤q*(J/(1-L)))

variable {I : Type} [Fintype I] [DecidableEq I]

theorem graph_neighbour_necessary (A : M I) (tf : R4Sphere.TF A) {w : V I} (hw : capacities w) (S : Finset I)
    (minimum : ∀ U,insideCost A w S ≤ insideCost A w U)
    {T x z : ℝ} (tp : 0<T) (xp : 0<x) (yp : 1/2<1-x) (mx : ∑ i,shore w S i=x)
    (jval : energy A (shore w Sᶜ)=shoreJ T x z) (bad : T≤beta A w) :
    NeighbourOuter T x z (insideCost A w S) (form A (shore w S) (shore w Sᶜ)/(x*(1-x))) := by
  let y:=1-x
  let X:=shore w S
  let Y:=shore w Sᶜ
  let ν i:=Y i/y
  have y0 : 0<y := by dsimp [y];linarith
  have my : (∑ k,Y k)=y := by
    have parts:=congrArg (fun v : V I=>∑ j,v j) (shore_decomposition w S)
    change (∑ k,(shore w S k+shore w Sᶜ k))=∑ k,w k at parts
    rw [sum_add_distrib,mx,hw.2] at parts;dsimp [Y,y];linarith
  have v : capacities ν := ⟨fun i=>div_nonneg (shore_nonneg hw _ i) y0.le,by
    simp only [ν,div_eq_mul_inv,←sum_mul,my,mul_inv_cancel₀ y0.ne']⟩
  have restore : (fun i=>X i+y*ν i)=w := by
    have eq : (fun i=>X i+y*ν i)=(fun i=>X i+Y i) := by funext i;dsimp [ν];field_simp
    rw [eq];exact shore_decomposition w S
  have mu : energy A ν=shoreJ T x z/y^2 := by
    have f : ν=(fun i=>(1/y)*Y i) := by funext i;dsimp [ν];ring
    rw [f];change R4Rounding.cost A (fun i=>1/y*Y i)=_
    rw [R4Rounding.costScale];change (1/y)^2*energy A (shore w Sᶜ)=_;rw [jval];ring
  have r : average ν (row A ν)=2*(shoreJ T x z/y^2) := by rw [←mu];change form A ν ν=2*(form A ν ν/2);ring
  have split := R4Rounding.splitCost A tf.symmetry X Y 1 1
  change _=_ at split
  have full : (fun i=>X i+Y i)=w := shore_decomposition w S
  simp only [one_mul,one_pow,mul_one,full] at split
  have diff : energy A w-insideCost A w S=form A X Y := by
    change energy A w=energy A X+energy A Y+form A X Y at split
    change energy A w-(energy A X+energy A Y)=_;linarith only [split]
  have L := (priced_moments A tf.symmetry hw S mx my xp y0).2.2.2.2
  rw [diff] at L
  change average ν (fun i=>row A X i/x)=form A X Y/(x*y) at L
  have a : energy A X=insideCost A w S-shoreJ T x z := by
    change energy A X=energy A X+energy A (shore w Sᶜ)-_;rw [jval];ring
  have law:=neighbour_moment_ledger A tf X ν (shore_nonneg hw _) v xp yp mx (by ring)
    tp (restore ▸ bad) (minimum_support_price A tf w S minimum xp y0)
  dsimp only at law
  rw [r,mu,L,a] at law
  exact ⟨_,_,law⟩
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.graph_neighbour_necessary
