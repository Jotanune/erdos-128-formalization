import Main_CensusGram
import Main_CensusFold
open Finset R3Spectral SpectralReplay R2Census
namespace SparseHalfSuite.Census
open ReplayBounds
noncomputable section

def dimension:Primal→Nat
  | .cut _=>1
  | .gram _ v=>v[0]!.size

def trial (p:Primal) (i:Nat):Fin (dimension p)→ℝ:=match p with
  | .cut side=>fun _=>if side.testBit i then 1 else -1
  | .gram scale v=>fun k=>((v[i]!)[k.val]!:ℝ)/(scale:ℝ)

def trialGram (g:Graph) (p:Primal):M (Fin g.units.size):=privateGram (fun i=>trial p i.val)

theorem row_cast (u v:Array Int) {d:Nat} (len:u.size=d) (s:Nat) :
    (∑ k:Fin d,(u[k.val]!:ℝ)/s*((v[k.val]!:ℝ)/s))=(R2Census.dot u v:ℝ)/(s:ℝ)^2:=by
  subst d
  rw [dot_sum];push_cast
  conv_rhs => rw [div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl;intro k _;ring

theorem row_parameters {g:Graph} {scale:Nat} {rows:Array (Array Int)}
    (fit:Admissible g (.gram scale rows)) (i:Fin g.units.size):
    0<scale ∧ rows[i.val]!.size=rows[0]!.size ∧ R2Census.dot rows[i.val]! rows[i.val]!≤(scale:Int)^2:=by
  obtain ⟨pos,len,checks⟩:=fit
  have bound:i.val<rows.size:=len.symm▸i.isLt
  rw [getElem!_pos rows i.val bound]
  exact ⟨pos,checks i.val bound⟩

theorem trial_corr (g:Graph) (p:Primal) (fit:Admissible g p):trialGram g p∈corr:=by
  apply private_gram_corr
  intro i
  cases p with
  | cut side=>by_cases b:side.testBit i.val=true <;> simp [gramRows,trial,dimension,b]
  | gram s rows=>
    obtain ⟨positive,len,cap⟩:=row_parameters fit i
    change (∑ k:Fin rows[0]!.size,((rows[i.val]!)[k.val]!:ℝ)/s*(((rows[i.val]!)[k.val]!:ℝ)/s))≤1
    rw [row_cast _ _ len]
    have sp:0<(s:ℝ):=by exact_mod_cast positive
    apply (div_le_one (sq_pos_of_pos sp)).mpr;exact_mod_cast cap

theorem trial_off_diagonal (g:Graph) (p:Primal) (fit:Admissible g p) {i j:Fin g.units.size} (ne:i≠j):
    (scalePrice p:ℝ)*(1+trialGram g p i j)=(unitPrice p i.val j.val:ℝ):=by
  unfold trialGram privateGram;rw [if_neg ne,add_zero]
  cases p with
  | cut bits=>by_cases a:bits.testBit i.val=true <;> by_cases b:bits.testBit j.val=true <;>
      norm_num [scalePrice,unitPrice,gramRows,trial,dimension,a,b]
  | gram s rows=>
    obtain ⟨positive,len,_⟩:=row_parameters fit i
    have nonzero:(s:ℝ)≠0:=by exact_mod_cast Nat.ne_zero_of_lt positive
    change (((s:Int)^2:Int):ℝ)*(1+(∑ k:Fin rows[0]!.size,((rows[i.val]!)[k.val]!:ℝ)/s*(((rows[j.val]!)[k.val]!:ℝ)/s)))=_
    rw [row_cast _ _ len]
    dsimp [unitPrice];push_cast
    field_simp

theorem scale_positive (g:Graph) (p:Primal) (fit:Admissible g p):0<scalePrice p:=by
  cases p with
  | cut=>change 0<(1:Int);decide
  | gram k rows=>
    have h:0<k:=fit.1
    change 0<(k:Int)^2;positivity
end
end SparseHalfSuite.Census
#print axioms SparseHalfSuite.Census.row_cast
#print axioms SparseHalfSuite.Census.row_parameters
#print axioms SparseHalfSuite.Census.trial_corr
#print axioms SparseHalfSuite.Census.trial_off_diagonal
#print axioms SparseHalfSuite.Census.scale_positive
