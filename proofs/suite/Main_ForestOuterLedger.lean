import Main_ForestGraphTerminal
import Main_ForestTilt
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open Minimum PathStructure DegreeReduction FiniteRows Forest Deletion
noncomputable section

def shoreJ (T x z : ℝ) :=
  let y := 1-x
  4*T*y^2+z*(min (2/47) (2/47+cutEnvelope x-T)-4*T*y^2)

def ForestOuter (T x z i L : ℝ) : Prop :=
  let y := 1-x
  let j := shoreJ T x z
  let P := i+x*y*L
  1/3≤x ∧ x≤23/50 ∧ 0≤ i-j ∧ 4*T*y^2≤j ∧ T≤ i-j+cutEnvelope x ∧
  1/25< i ∧ 2486/10000<2*P ∧ 2*P<3197/10000 ∧
  ((1/25)/(1-1/42)^2< i → P<((3197/10000)-(1/42)^2/2)/(2*(1-(1/42)^2)))

theorem root_shore_span {x z i L : ℝ} {upper : Bool} (fit : InBox (coord4 x z i L) (forestRoot upper)) :
    1/3≤x ∧ x≤23/50 := by
  have a:=fit 0;cases upper <;> norm_num [forestRoot,coord4] at a <;> constructor <;> linarith

variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

theorem outer_ledger (sy : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    {w : V I} (hw : capacities w) (S : Finset I)
    (low : DensityCut (Set.Iio (2486/10000)) (1/25)) (high : DensityCut (Set.Ioi (3197/10000)) (1/25))
    {T z : ℝ} (floor : 4899/200000≤T) (bad : T≤beta (matrixOf E) w) :
    let A := matrixOf E
    let x := value w S
    let y := 1-x
    let i := insideCost A w S
    let L := form A (shore w S) (shore w Sᶜ)/(x*y)
    (∀ U,i ≤ insideCost A w U) → 1/3≤x → x≤23/50 → energy A (shore w Sᶜ)=shoreJ T x z →
    ForestOuter T x z i L ∧ energy A w=i+x*y*L ∧ energy A (shore w S)=i-shoreJ T x z := by
  intro A x y i L minimum xl xh j
  have tr := Deletion.matrix_triangle E sy ir tf
  have ys : 1/2<y := by dsimp [y];linarith only [xh]
  have xp : 0<x := by linarith only [xl]
  have xy : 0<x*y := mul_pos xp (by linarith)
  have mx : (∑ k,shore w S k)=x := by simp [value,x,shore]
  have my : (∑ k,shore w Sᶜ k)=y := by
    have parts:=congrArg (fun v : V I=>∑ j,v j) (shore_decomposition w S)
    change (∑ k,(shore w S k+shore w Sᶜ k))=∑ j,w j at parts
    rw [sum_add_distrib,mx,hw.2] at parts;dsimp [y];linarith
  have sum : energy A (shore w S)+energy A (shore w Sᶜ)=i := rfl
  have jX : energy A (shore w S)=i-shoreJ T x z := by linarith only [sum,j]
  have decomp := R4Rounding.splitCost A tr.symmetry (shore w S) (shore w Sᶜ) 1 1
  simp only [one_mul,one_pow,mul_one,shore_decomposition] at decomp
  have cval : x*y*L=form A (shore w S) (shore w Sᶜ) := by dsimp [L];field_simp
  have P : energy A w=i+x*y*L := by rw [cval,←sum];exact decomp
  have cheap : 1/25< i := by
    by_contra! h
    have small := one_twenty_fifth_cut E sy ir tf Completion.discrete_completion_proved hw S
      (by change x≤1/2;linarith only [xh]) h
    linarith only [small,bad,floor]
  have interior := shore_envelope sy ir tf hw Completion.discrete_completion_proved S rfl xl (by change x≤1/2;linarith only [xh])
  have paid := proportional_shore A tr.symmetry hw Sᶜ my ys.le bad
  have nn : 0≤energy A (shore w S) := div_nonneg (nonnegative_form A
    (fun k l=>by rcases tr.entries k l with h|h <;> simp [A,h]) _ _ (shore_nonneg hw _) (shore_nonneg hw _)) (by norm_num)
  have densities : 2486/10000<2*energy A w ∧ 2*energy A w<3197/10000 := by
    by_contra! fail
    have outside : 2*energy A w≤2486/10000 ∨ 3197/10000≤2*energy A w := by
      by_cases h : 2486/10000<2*energy A w
      · exact Or.inr (fail h)
      · exact Or.inl (le_of_not_gt h)
    obtain ⟨U,hu⟩:=density_cut_bounds A tr w hw low high outside
    exact cheap.not_ge ((minimum U).trans hu)
  refine ⟨⟨xl,xh,jX ▸ nn,j ▸ paid,?_,cheap,P ▸ densities.1,P ▸ densities.2,?_⟩,P,jX⟩
  · rw [←jX];exact bad.trans interior
  · intro price;rw [←P];exact tilted_cap A tr w hw high minimum price
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.root_shore_span
#print axioms SparseHalfSuite.Cuts.outer_ledger
