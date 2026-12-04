import Main_ForestOuterLedger
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction FiniteRows
noncomputable section

def PureOuter (T x z : ℝ) : Prop :=
  let y := 1-x
  let μ := shoreJ T x z/y^2
  μ-4*T+(4*T+μ)^2/(1+4*T)<(2*μ)^2 → T≤x*y*μ

variable {I : Type} [Fintype I] [DecidableEq I]

theorem pure_outer_necessary (A : M I) (tf : R4Sphere.TF A) {w : V I} (hw : capacities w) (S : Finset I)
    {T x z : ℝ} (tp : 0≤T) (ybig : 1/2<1-x) (mx : ∑ i,shore w S i=x)
    (jval : energy A (shore w Sᶜ)=shoreJ T x z) (bad : T≤beta A w) : PureOuter T x z := by
  let y:=1-x
  let X:=shore w S
  let Y:=shore w Sᶜ
  let ν i:=Y i/y
  have yp : 0<y := by dsimp [y];linarith
  have my : (∑ k,Y k)=y := by
    have parts:=congrArg (fun v : V I=>∑ j,v j) (shore_decomposition w S)
    change (∑ k,(shore w S k+shore w Sᶜ k))=∑ k,w k at parts
    rw [sum_add_distrib,mx,hw.2] at parts;dsimp [Y,y];linarith
  have v : capacities ν := ⟨fun i=>div_nonneg (shore_nonneg hw _ i) yp.le,by
    simp only [ν,div_eq_mul_inv,←sum_mul,my,mul_inv_cancel₀ yp.ne']⟩
  have restore : (fun i=>X i+y*ν i)=w := by
    have eq : (fun i=>X i+y*ν i)=(fun i=>X i+Y i) := by funext i;dsimp [ν];field_simp
    rw [eq];exact shore_decomposition w S
  have mu : energy A ν=shoreJ T x z/y^2 := by
    have scale := R4Rounding.costScale A Y (1/y)
    have f : ν=(fun i=>(1/y)*Y i) := by funext i;dsimp [ν];ring
    rw [f];change R4Rounding.cost A (fun i=>1/y*Y i)=_
    rw [scale];change (1/y)^2*energy A (shore w Sᶜ)=_;rw [jval];ring
  intro guard
  rw [←mu] at guard ⊢
  have test := pure_moment_guard A tf X ν (shore_nonneg hw _) v ybig tp (by dsimp [X,y];linarith only [mx])
    (restore ▸ bad) guard
  let q:=1-1/(2*y)
  have q0 : 0<q := sub_pos.mpr ((div_lt_one (show 0<2*y by linarith)).mpr (by change 1<2*y;linarith))
  change 0≤(energy A ν*(1-2*q)-T/y^2)/q at test
  have sign := (le_div_iff₀ q0).mp test;rw [zero_mul] at sign
  have scaled := mul_nonneg sign (sq_nonneg y)
  have id : (energy A ν*(1-2*q)-T/y^2)*y^2=x*y*energy A ν-T := by dsimp [q,y];field_simp [show 1-x≠0 by linarith];ring
  change T≤x*y*energy A ν
  exact sub_nonneg.mp (id ▸ scaled)
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.pure_outer_necessary
