import Main_PolicyDecoyFace
open SpectralReplay Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def raySign (p : Bool) (i : Fin 13) : ℝ:=if p then edgeSign i else -edgeSign i
def edgeMotion (w : V (Fin 13)) (p : Bool) (t : ℝ) (i : Fin 13) : ℝ:=
  w i/2+t*(w i*raySign p i)

/-- The normalized kernel direction is unique up to scale. In either
orientation the two walls are reached at exactly the same positive time. -/
theorem isolated_edge_opening (g : Graph) (p : Bool) (size : g.units.size=13)
    (pair : g.units[11]! = g.units[12]!) (good : g.valid=true)
    (layout : ∀ i j : Fin 13,g.adj i.val j.val=decoyAdj i j) :
    let w : V (Fin 13):=fun i=>vertexWeight g i.val
    (∀ u : V (Fin 13),(∑ i,∑ j,if g.adj i.val j.val then w i*w j*(u i+u j)^2 else 0)=0 ↔
      ∃ c : ℝ,∀ i,u i=c*edgeSign i) ∧ signlessSum w (raySign p)=0 ∧
    (∀ t : ℝ,0≤t → t≤1/2 → (∑ i,edgeMotion w p t i)=1/2 ∧
      ∀ i,0≤edgeMotion w p t i ∧ edgeMotion w p t i≤w i) ∧
    (∀ i,edgeMotion w p (1/2) i=openedValue g p i.val) ∧
    (∀ t : ℝ,1/2<t → ∃ i,w i<edgeMotion w p t i) := by
  intro w
  obtain ⟨mass,pos,_,_⟩:=valid_full_graph g good
  have positive (i : Fin 13) : 0<w i:=by
    have hi : i.val<g.units.size:=by rw [size];exact i.isLt
    change 0<(g.units[i.val]!:ℝ)/g.units.toList.sum
    rw [getElem!_pos g.units i.val hi]
    exact div_pos (by exact_mod_cast pos ⟨i.val,hi⟩) (by exact_mod_cast Nat.pos_of_ne_zero mass)
  have a : w 11=w 12:=by change (g.units[11]!:ℝ)/_= (g.units[12]!:ℝ)/_;rw [pair]
  have sum0 : (∑ i,w i*edgeSign i)=0:=by
    have row (i : Fin 13) : w i*edgeSign i=(if i=11 then w i else 0)-(if i=12 then w i else 0):=by
      by_cases e : i=11
      · subst i;norm_num [edgeSign,show (11 : Fin 13)≠12 by decide]
      · by_cases f : i=12 <;> simp [e,f,edgeSign]
    simp_rw [row];rw [sum_sub_distrib];simp [a]
  have mid:= (initial_face g mass pos).quota
  have half : (∑ i : Fin 13,w i/2)=1/2:=by
    have eq:=(finCongr size).sum_comp (fun i : Fin 13=>w i/2)
    exact eq.symm.trans mid
  refine ⟨fun u=>by simp_rw [layout];exact decoy_zero_mode w u positive,?_,?_,?_,?_⟩
  · apply (decoy_zero_mode w _ positive).mpr
    cases p
    · exact ⟨-1,fun i=>by simp [raySign]⟩
    · exact ⟨1,fun i=>by simp [raySign]⟩
  · intro t lo hi
    constructor
    · unfold edgeMotion;rw [sum_add_distrib,←mul_sum,half]
      cases p <;> simp [raySign,mul_neg,sum_neg_distrib,sum0]
    · intro i
      have wp:=positive i
      have price:=mul_le_mul_of_nonneg_right hi wp.le
      have gain:=mul_nonneg lo wp.le
      cases p <;> by_cases ea : i=11 <;> by_cases eb : i=12 <;>
        simp [edgeMotion,raySign,edgeSign,ea,eb] at * <;> constructor <;> linarith
  · intro i
    have e11 : i=11 ↔ i.val=11:=Fin.ext_iff
    have e12 : i=12 ↔ i.val=12:=Fin.ext_iff
    cases p <;> by_cases ea : i.val=11 <;> by_cases eb : i.val=12 <;>
      simp [edgeMotion,raySign,edgeSign,openedValue,fullTip,idleTip,e11,e12,w,ea,eb] <;> first | omega | ring
  · intro t hi;cases p
    · refine ⟨12,?_⟩
      have k:=mul_lt_mul_of_pos_right hi (positive 12)
      norm_num [edgeMotion,raySign,edgeSign,show (12 : Fin 13)≠11 by decide];linarith
    · refine ⟨11,?_⟩
      have k:=mul_lt_mul_of_pos_right hi (positive 11)
      norm_num [edgeMotion,raySign,edgeSign];linarith
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.isolated_edge_opening
