import Main_ColoredGeoEncoding
import Mathlib.Data.Fintype.Perm
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts
open Cuts Minimum PentagonGluing
noncomputable section

abbrev ColourSix := (Fin 6→Bool) × (Fin 6→Fin 6→Bool)
def renameSix (a : ColourSix) (s : Equiv.Perm (Fin 6)) : ColourSix :=
  (fun i=>a.1 (s i),fun i j=>a.2 (s i) (s j))
def orbitNumerator (k l : PairKind) (c : ℕ) (a : ColourSix) : ℕ:=
  ∑ s : Equiv.Perm (Fin 6),labelledProduct k l c (renameSix a s).1 (renameSix a s).2

theorem orbit_invariant (k l : PairKind) (c : ℕ) (a : ColourSix) (s : Equiv.Perm (Fin 6)) :
    orbitNumerator k l c (renameSix a s)=orbitNumerator k l c a := by
  let e : Equiv.Perm (Fin 6) ≃ Equiv.Perm (Fin 6):=Equiv.mulLeft s
  exact e.sum_comp (fun t=>labelledProduct k l c (renameSix a t).1 (renameSix a t).2)

variable {I : Type} [Fintype I] [DecidableEq I]
theorem geometric_orbit_average (E : I→I→Prop) [DecidableRel E] (S : Finset I)
    (w : V I) (hw : capacities w) (sy : symm (matrixOf E)) (k l : PairKind) (c : ℕ) :
    average (sample w 6) (fun u=>(orbitNumerator k l c (observation E S u):ℝ)/2880)=
      geoValue (matrixOf E) w S k*geoValue (matrixOf E) w S l*average (productLaw w w) (pairClass E S c) := by
  let F (u : Fin 6→I):=geoSample (matrixOf E) S k (u 0,u 1)*geoSample (matrixOf E) S l (u 2,u 3)*pairClass E S c (u 4,u 5)
  have size : Fintype.card (Equiv.Perm (Fin 6))=720:=by rw [Fintype.card_perm,Fintype.card_fin];decide
  have point (u : Fin 6→I) : (orbitNumerator k l c (observation E S u):ℝ)/2880=symmetrize F u := by
    have common (t : Equiv.Perm (Fin 6)) : (labelledProduct k l c (renameSix (observation E S u) t).1
      (renameSix (observation E S u) t).2:ℝ)=4*F (u ∘ t):=by
      have price:=product_numerator_exact E S k l c (u ∘ t)
      change (_:ℝ)/4=F (u ∘ t) at price
      exact (div_eq_iff (by norm_num : (4:ℝ)≠0)).mp price |>.trans (mul_comm _ _)
    let old := Fintype.ofInjective (fun s : Equiv.Perm (Fin 6)=>(s : Fin 6→Fin 6)) (fun _ _ h=>Equiv.ext (congrFun h))
    have inst : old=(@Equiv.instFintype (Fin 6) (Fin 6) _ _ _ _):=Subsingleton.elim _ _
    unfold orbitNumerator symmetrize
    change _ = (∑ s ∈ @Finset.univ _ old,F (u ∘ s))/(@Fintype.card _ old:ℝ)
    have card_old : @Fintype.card _ old=720:=by rw [inst];exact size
    rw [card_old]
    conv_rhs => rw [inst]
    rw [Nat.cast_sum]
    simp_rw [common]
    rw [←mul_sum];norm_num
    have sums : (∑ s : Equiv.Perm (Fin 6),F (u ∘ s))=(∑ s∈@Finset.univ _ (@Equiv.instFintype (Fin 6) (Fin 6) _ _ _ _),F (u ∘ s)):=by
      congr 2
    linarith only [sums]
  simp_rw [point]
  rw [expectation_symmetrize]
  change average (sample w 6) (fun u=>geoSample (matrixOf E) S k (u 0,u 1)*geoSample (matrixOf E) S l (u 2,u 3)*pairClass E S c (u 4,u 5))=_
  rw [triple_factor,geo_mean _ sy w hw,geo_mean _ sy w hw]
end
end SparseHalfSuite.ColoredCuts
#print axioms SparseHalfSuite.ColoredCuts.orbit_invariant
#print axioms SparseHalfSuite.ColoredCuts.geometric_orbit_average
