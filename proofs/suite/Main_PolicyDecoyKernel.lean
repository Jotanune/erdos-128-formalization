import Main_PolicyHybridWalk
open Finset R3Spectral
namespace SparseHalfSuite.ReplayBounds
noncomputable section

def decoyRows : Array ℕ:=#[396,792,561,99,198,1036,1048,1041,1027,1030,992,4096,2048]
def decoyAdj (i j : Fin 13) : Bool:=(decoyRows[i.val]!).testBit j.val
def edgeSign (i : Fin 13) : ℝ:=if i=11 then 1 else if i=12 then -1 else 0
def signlessSum (w u : V (Fin 13)) : ℝ:=
  ∑ i,∑ j,if decoyAdj i j then w i*w j*(u i+u j)^2 else 0

theorem decoy_zero_mode (w u : V (Fin 13)) (positive : ∀ i,0<w i) :
    signlessSum w u=0 ↔ ∃ c : ℝ,∀ i,u i=c*edgeSign i := by
  classical
  have pos (i j : Fin 13) : 0≤(if decoyAdj i j then w i*w j*(u i+u j)^2 else 0) := by
    split
    · exact mul_nonneg (mul_pos (positive _) (positive _)).le (sq_nonneg _)
    · rfl
  constructor
  · intro zero
    have rowzero:=Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i∈univ)=>sum_nonneg (fun j _=>pos i j)) |>.mp zero
    have eq (i j : Fin 13) (e : decoyAdj i j=true) : u i+u j=0 := by
      have z:=(Finset.sum_eq_zero_iff_of_nonneg (fun k (_ : k∈univ)=>pos i k)).mp (rowzero i (mem_univ i)) j (mem_univ j)
      simp only [e,if_true] at z
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left (mul_pos (positive i) (positive j)).ne')
    have cycle : u 0=0 := by
      linarith only [eq 0 2 (by decide),eq 2 4 (by decide),eq 4 1 (by decide),eq 1 3 (by decide),eq 3 0 (by decide)]
    have two : u 2=0:=by linarith only [cycle,eq 0 2 (by decide)]
    have three : u 3=0:=by linarith only [cycle,eq 0 3 (by decide)]
    have one : u 1=0:=by linarith only [three,eq 1 3 (by decide)]
    have four : u 4=0:=by linarith only [two,eq 2 4 (by decide)]
    have five : u 5=0:=by linarith only [two,eq 2 5 (by decide)]
    have six : u 6=0:=by linarith only [three,eq 3 6 (by decide)]
    have seven : u 7=0:=by linarith only [cycle,eq 0 7 (by decide)]
    have eight : u 8=0:=by linarith only [cycle,eq 0 8 (by decide)]
    have nine : u 9=0:=by linarith only [one,eq 1 9 (by decide)]
    have ten : u 10=0:=by linarith only [five,eq 5 10 (by decide)]
    have last : u 12= -u 11:=by linarith only [eq 11 12 (by decide)]
    refine ⟨u 11,?_⟩
    intro i
    fin_cases i <;> norm_num [edgeSign, Fin.ext_iff] <;> first | assumption | rfl
  · rintro ⟨c,eq⟩
    have edges : ∀ i j : Fin 13,decoyAdj i j=true →
        (i.val<11 ∧ j.val<11) ∨ (i=11 ∧ j=12) ∨ (i=12 ∧ j=11):=by decide
    apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _
    by_cases edge : decoyAdj i j=true
    · simp only [edge,if_true,eq]
      rcases edges i j edge with ⟨hi,hj⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · have zero (k : Fin 13) (h : k.val<11) : edgeSign k=0 := by
          have a : k≠11:=by intro e;subst k;norm_num at h
          have b : k≠12:=by intro e;subst k;norm_num at h
          simp [edgeSign,a,b]
        simp [zero i hi,zero j hj]
      · norm_num [edgeSign,show (12 : Fin 13)≠11 by decide]
      · norm_num [edgeSign,show (12 : Fin 13)≠11 by decide]
    · simp [edge]
end
end SparseHalfSuite.ReplayBounds
#print axioms SparseHalfSuite.ReplayBounds.decoy_zero_mode
