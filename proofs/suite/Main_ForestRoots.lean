import Main_SmallCutPhysical
import Main_Forest
import Main_PureCut
import Main_RegionalSections
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open DegreeReduction Minimum PathStructure Deletion Forest
noncomputable section

def coord4 {α : Type} (x z i l : α) (k : Fin 4) :=
  if k=0 then x else if k=1 then z else if k=2 then i else l

def forestRoot (upper : Bool) : Box :=
  ⟨coord4 (if upper then 3/8 else 1/3) 0 (1/25) 0,
   coord4 (if upper then 23/50 else 3/8) 1 (2/47) 1⟩

theorem interpolate_energy {lo j hi : ℝ} (a : lo≤j) (b : j≤hi) :
    ∃ z,0≤z ∧ z≤1 ∧ j=lo+z*(hi-lo) := by
  by_cases same : hi=lo
  · exact ⟨0,by norm_num,by norm_num,by linarith⟩
  have pos : 0<hi-lo := by have := a.trans b;exact sub_pos.mpr (lt_of_le_of_ne this (Ne.symm same))
  refine ⟨(j-lo)/(hi-lo),div_nonneg (sub_nonneg.mpr a) pos.le,(div_le_one pos).mpr (by linarith),?_⟩
  field_simp

variable {I : Type} [Fintype I] [DecidableEq I]
theorem forest_root_of_violator (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E)
    (ir : Irreflexive E) (tf : TriangleFree E) {w : V I} (hw : capacities w)
    (published : DiscreteCompletion) (bipartition : R4Rounding.LargeCut (2/47))
    {T : ℝ} (floor : 4899/200000≤T) (violator : T≤beta (matrixOf E) w) :
    ∃ (S : Finset I) (z : ℝ) (upper : Bool),
      let A := matrixOf E
      let x := value w S
      let y := 1-x
      let i := insideCost A w S
      let j := energy A (shore w Sᶜ)
      let l := form A (shore w S) (shore w Sᶜ)/(x*y)
      (∀ U, i ≤ insideCost A w U) ∧
        j=4*T*y^2+z*(min (2/47) (2/47+cutEnvelope x-T)-4*T*y^2) ∧
        InBox (coord4 x z i l) (forestRoot upper) := by
  let A := matrixOf E
  have tr := matrix_triangle E sy ir tf
  obtain ⟨S,minimum,cost,small⟩ := minimum_from_unweighted A tr hw bipartition
  let x := value w S
  let y := 1-x
  let i := insideCost A w S
  let j := energy A (shore w Sᶜ)
  let u := energy A (shore w S)
  let C := form A (shore w S) (shore w Sᶜ)
  have mx : (∑ k,shore w S k)=x := by simp [x,value,shore]
  have my : (∑ k,shore w Sᶜ k)=y := by
    have eq := congrArg (fun f : V I=>∑ k,f k) (shore_decomposition w S)
    change (∑ k,(shore w S k+shore w Sᶜ k))=∑ k,w k at eq
    rw [sum_add_distrib,hw.2,mx] at eq;dsimp [y];linarith
  rw [mx] at small
  have domain := shifted_outer_domain E sy ir tf hw S (x:=x) rfl small cost published floor violator
  have ip : 1/25 < i := by
    by_contra! h
    have cheap := one_twenty_fifth_cut E sy ir tf published hw S small h
    linarith only [floor,violator,cheap]
  have u0 : 0≤u := div_nonneg (nonnegative_form A
    (fun k l=>by rcases tr.entries k l with h|h <;> simp [A,h])
    _ _ (shore_nonneg hw _) (shore_nonneg hw _)) (by norm_num)
  have cut : u+j≤2/47 := cost
  have pay := shore_envelope sy ir tf hw published S (x:=x) rfl domain.1.le small
  change beta A w≤u+cutEnvelope x at pay
  have bottom := proportional_shore A tr.symmetry hw Sᶜ my (by dsimp [y];linarith) violator
  obtain ⟨z,z0,z1,hz⟩ := interpolate_energy (j:=j) (hi:=min (2/47) (2/47+cutEnvelope x-T)) bottom
    (le_min (by linarith only [u0,cut]) (by linarith only [cut,violator,pay]))
  have xy : 0<x*y := mul_pos (by linarith [domain.1]) (by dsimp [y];linarith)
  have non : 0≤C := nonnegative_form A
    (fun k l=>by rcases tr.entries k l with h|h <;> simp [A,h])
    _ _ (shore_nonneg hw _) (shore_nonneg hw _)
  have cross : C≤x*y := by
    have rowCap k : row A (shore w Sᶜ) k≤y := by
      rw [←my];exact sum_le_sum fun l _=>mul_le_of_le_one_left (shore_nonneg hw _ l)
        (by rcases tr.entries k l with h|h <;> simp [A,h])
    have b := sum_le_sum (s:=univ) (fun k _=>mul_le_mul_of_nonneg_left (rowCap k) (shore_nonneg hw S k))
    rw [←sum_mul,mx] at b;exact b
  have l0 := div_nonneg non xy.le
  have l1 := (div_le_one xy).mpr cross
  by_cases left : x≤3/8
  · refine ⟨S,z,false,minimum,hz,?_⟩
    change InBox (coord4 x z i (C/(x*y))) (forestRoot false)
    intro k;fin_cases k <;> simp (config := {decide := true}) [forestRoot,coord4] <;> norm_num <;> first | exact ⟨domain.1.le,left⟩ | exact ⟨z0,z1⟩ | exact ⟨ip.le,cost⟩ | exact ⟨l0,l1⟩
  · refine ⟨S,z,true,minimum,hz,?_⟩
    change InBox (coord4 x z i (C/(x*y))) (forestRoot true)
    intro k;fin_cases k <;> simp (config := {decide := true}) [forestRoot,coord4] <;> norm_num <;> first | exact ⟨le_of_not_ge left,domain.2.le⟩ | exact ⟨z0,z1⟩ | exact ⟨ip.le,cost⟩ | exact ⟨l0,l1⟩
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.interpolate_energy
#print axioms SparseHalfSuite.Cuts.forest_root_of_violator
