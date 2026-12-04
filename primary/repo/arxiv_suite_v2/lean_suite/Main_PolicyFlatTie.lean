import Main_PolicyFlatPrice
import HalfExtremes
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

theorem lift_pair {U : Array ℕ} (size : 2≤U.size) (j : ℕ) :
    liftDirection U (pairMotion U.size) j=
      (if U[0]! = j then (1:ℝ) else 0)-(if U[1]! = j then 1 else 0) := by
  let a : Fin U.size:=⟨0,by omega⟩
  let b : Fin U.size:=⟨1,by omega⟩
  have ea : labelAt U a=U[0]! := (getElem!_pos U 0 (by omega)).symm
  have eb : labelAt U b=U[1]! := (getElem!_pos U 1 (by omega)).symm
  have term (k : Fin U.size) : (if labelAt U k=j then pairMotion U.size k else 0)=
      (if k=a then (if U[0]! = j then (1:ℝ) else 0) else 0)-(if k=b then (if U[1]! = j then 1 else 0) else 0) := by
    by_cases zero : k=a
    · subst k
      have ne : a≠b := by intro e;have h:=congrArg Fin.val e;change (0:ℕ)=1 at h;omega
      simp [pairMotion,ea,ne,a]
    · by_cases first : k=b
      · subst k;simp [pairMotion,eb,zero,b];split <;> simp_all
      · have z : k.val≠0 := fun h=>zero (Fin.ext h)
        have o : k.val≠1 := fun h=>first (Fin.ext h)
        simp [pairMotion,zero,first,z,o]
  unfold liftDirection;simp only [term,sum_sub_distrib];simp

theorem flat_energy_constant (g : Graph) (s : State) (x : ℕ→ℝ) (truth : FaceState g s x)
    (good : g.valid=true) (size : 2≤s.active.size) (flat : flatActive g s=true) (same : samePrice g s=true) (t : ℝ) :
    SparseHalfSuite.energy (fullAdj g) (fun i=>x i.val+t*liftDirection s.active (pairMotion s.active.size) i.val)=
      SparseHalfSuite.energy (fullAdj g) (fun i=>x i.val) := by
  let U:=s.active
  let k₀ : Fin U.size:=⟨0,by change 0<s.active.size;omega⟩
  let k₁ : Fin U.size:=⟨1,by change 1<s.active.size;omega⟩
  have valid (k : Fin U.size) : U[k.val]!<g.units.size := by
    rw [getElem!_pos U k.val k.isLt];exact truth.indices _ (List.getElem_mem (l:=U.toList) (by exact k.isLt))
  let a : Fin g.units.size:=⟨U[0]!,valid k₀⟩
  let b : Fin g.units.size:=⟨U[1]!,valid k₁⟩
  let w (i : Fin g.units.size):=x i.val
  obtain ⟨_,_,sy,diag⟩:=valid_full_graph g good
  have equal : integerPrice g s U[0]! = integerPrice g s U[1]! := beq_iff_eq.mp same
  have fields : row (fullAdj g) w a=row (fullAdj g) w b := by
    rw [physical_frozen_price g s x truth flat k₀ (valid k₀),physical_frozen_price g s x truth flat k₁ (valid k₁),frozen_exact,frozen_exact,equal]
  have no : fullAdj g b a=0 := by
    have e:=flat_rows g s flat k₁ k₀
    change (g.adj U[1]! U[0]!)=false at e
    unfold fullAdj;change (if g.adj U[1]! U[0]! then (1:ℝ) else 0)=0
    simp [e]
  have motion : (fun i : Fin g.units.size=>x i.val+t*liftDirection U (pairMotion U.size) i.val)=SparseHalfSuite.move w b a t := by
    funext i;rw [lift_pair size];unfold SparseHalfSuite.move SparseHalfSuite.atom
    simp only [Fin.ext_iff,w,a,b]
    change x i.val+t*((if U[0]! = i.val then (1:ℝ) else 0)-(if U[1]! = i.val then 1 else 0))=x i.val+t*((if i.val=U[0]! then 1 else 0)-(if i.val=U[1]! then 1 else 0))
    by_cases ha : U[0]! = i.val <;> by_cases hb : U[1]! = i.val
    · simp only [if_pos ha,if_pos hb,if_pos ha.symm,if_pos hb.symm]
    · simp only [if_pos ha,if_neg hb,if_pos ha.symm,if_neg (Ne.symm hb)]
    · simp only [if_neg ha,if_pos hb,if_neg (Ne.symm ha),if_pos hb.symm]
    · simp only [if_neg ha,if_neg hb,if_neg (Ne.symm ha),if_neg (Ne.symm hb)]
  change SparseHalfSuite.energy (fullAdj g) (fun i=>x i.val+t*liftDirection U (pairMotion U.size) i.val)=_
  rw [motion,SparseHalfSuite.move_energy sy diag,fields,no];ring
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.lift_pair
#print axioms SparseHalfSuite.ReplayBounds.flat_energy_constant

