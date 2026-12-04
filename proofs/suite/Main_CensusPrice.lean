import Main_CensusTrial
open Finset R3Spectral SpectralReplay R2Census
namespace SparseHalfSuite.Census
open ReplayBounds
noncomputable section

def weight (g:Graph):V (Fin g.units.size):=fun i=>vertexWeight g i.val

def value (g:Graph):ℝ:=R4Sphere.sphereValue (fullAdj g) (weight g)

theorem integer_list_sum (f:Nat→Int) (n:Nat):((List.range n).map f).sum=∑ i∈range n,f i:=by
  induction n with
  | zero=>simp
  | succ n ih=>simp [List.range_succ,ih,sum_range_succ]

theorem tally_sum (g:Graph) (p:Primal):tally g p=∑ i:Fin g.units.size,∑ j:Fin g.units.size,
    if j < i then charge g p i.val j.val else 0:=by
  rw [tally,outer_charge,zero_add];simp_rw [integer_list_sum]
  let n:=g.units.size
  have full (i:Fin n):
      (∑ j:Fin n,if j < i then charge g p i.val j.val else 0)=∑ j∈range i.val,charge g p i.val j:=by
    change (∑ j:Fin n,if j.val < i.val then charge g p i.val j.val else 0)=_
    rw [Fin.sum_univ_eq_sum_range (fun j=>if j < i.val then charge g p i.val j else 0)]
    rw [←sum_filter]
    congr 1;ext j;simp only [mem_filter,mem_range]
    exact ⟨And.right,fun small=>⟨small.trans i.isLt,small⟩⟩
  change (∑ i∈range n,∑ j∈range i,charge g p i j)=_
  calc
    _=∑ i:Fin n,∑ j∈range i.val,charge g p i.val j := (Fin.sum_univ_eq_sum_range _ n).symm
    _= _ := sum_congr rfl (fun i _=>(full i).symm)

theorem trial_price (g:Graph) (p:Primal) (good:g.valid=true) (ok:Admissible g p):
    (g.units.toList.sum:ℝ)^2*(scalePrice p:ℝ)*gramCost (fullAdj g) (weight g) (trialGram g p)=(tally g p:ℝ):=by
  obtain ⟨positive,_,sy,ir⟩:=valid_full_graph g good
  let A:=fullAdj g
  let w:=weight g
  let X:=trialGram g p
  let F (i j:Fin g.units.size):=A i j*w i*w j*(1+X i j)
  let N:ℝ:=g.units.toList.sum
  let B:ℝ:=(scalePrice p:ℝ)
  have nx:N≠0:=by dsimp [N];exact_mod_cast positive
  have symmetric:F=Function.swap F:=by
    funext i j
    change A i j*w i*w j*(1+X i j)=A j i*w j*w i*(1+X j i)
    have a:A i j=A j i:=sy i j
    have b:X i j=X j i:=(trial_corr g p ok).1 i j
    rw [a,b];ring
  have diagonal (i):F i i=0:=by simp [F,A,ir i]
  let half (i j:Fin g.units.size):=if j < i then F i j else 0
  have decomp (i j:Fin g.units.size):F i j=half i j+half j i:=by
    rcases lt_trichotomy j i with lt|eq|gt
    · simp [half,lt,not_lt_of_ge lt.le]
    · subst j;simp [half,diagonal]
    · simp [half,gt,not_lt_of_ge gt.le];exact congrFun (congrFun symmetric i) j
  have split:(∑ i,∑ j,F i j)=2*(∑ i,∑ j,half i j):=by
    calc
      _=∑ i,∑ j,(half i j+half j i):=sum_congr rfl (fun i _=>sum_congr rfl (fun j _=>decomp i j))
      _=_:=by simp only [sum_add_distrib];rw [Finset.sum_comm (f:=fun i j=>half j i)];ring
  have pay:gramCost A w X=∑ i,∑ j,half i j:=by
    suffices h:2*gramCost A w X=∑ i,∑ j,F i j by rw [split] at h;linarith
    unfold gramCost form row dotCost
    rw [mul_div_cancel₀ _ (by norm_num: (2:ℝ)≠0)]
    simp_rw [Finset.mul_sum]
    rw [←sum_add_distrib];apply sum_congr rfl;intro i _
    rw [←sum_add_distrib];apply sum_congr rfl;intro j _;dsimp [F];ring
  have site (i j:Fin g.units.size):N^2*B*half i j=
      ((if j < i then charge g p i.val j.val else 0:Int):ℝ):=by
    by_cases small:j < i
    · rw [show half i j=F i j from if_pos small,if_pos small]
      by_cases edge:g.adj i j=true
      · have d:=trial_off_diagonal g p ok (Ne.symm (ne_of_lt small))
        change N^2*B*((if g.adj i j then (1:ℝ) else 0)*((g.units[i.val]!:ℝ)/N)*((g.units[j.val]!:ℝ)/N)*(1+X i j))=_
        simp only [edge,if_true,one_mul,charge,Int.cast_mul,Int.cast_ofNat,Nat.cast_mul]
        have eq:(unitPrice p i.val j.val:ℝ)=B*(1+X i j):=d.symm
        rw [eq];field_simp;ring
      · simp [half,F,A,fullAdj,charge,edge]
    · simp [half,small]
  change N^2*B*gramCost A w X=_
  rw [pay,tally_sum]
  simp only [Finset.mul_sum,Int.cast_sum]
  exact sum_congr rfl (fun i _=>sum_congr rfl (fun j _=>site i j))

theorem bound_real (g:Graph) (p:Primal) (ok:R2Census.bound g p=true):
    value g≤7/100:=by
  obtain ⟨good,fit,cost⟩:=packet g p ok
  have positive:=valid_full_graph g good
  have n0:(0:ℝ)<g.units.toList.sum:=by exact_mod_cast Nat.pos_of_ne_zero positive.1
  have s0:0<(scalePrice p:ℝ):=by exact_mod_cast scale_positive g p fit
  have paid:=trial_price g p good fit
  have num:100*(tally g p:ℝ)≤7*(g.units.toList.sum:ℝ)*(g.units.toList.sum:ℝ)*(scalePrice p:ℝ):=by
    have c:((100*tally g p:Int):ℝ)≤((7*(g.units.toList.sum:Int)*(g.units.toList.sum:Int)*scalePrice p:Int):ℝ):=Int.cast_le.mpr cost
    simpa only [Int.cast_mul,Int.cast_natCast,Int.cast_ofNat] using c
  let M:=gramCost (fullAdj g) (weight g) (trialGram g p)
  have signed:0≤((7/100:ℝ)-M)*((g.units.toList.sum:ℝ)^2*(scalePrice p:ℝ)):=by
    dsimp [M];rw [←paid] at num;nlinarith only [num]
  have actual:=nonneg_of_mul_nonneg_left signed (mul_pos (sq_pos_of_pos n0) s0)
  dsimp [M] at actual
  exact (census_value_le _ _ _ (trial_corr g p fit)).trans (by linarith only [actual])

end
end SparseHalfSuite.Census
#print axioms SparseHalfSuite.Census.integer_list_sum
#print axioms SparseHalfSuite.Census.tally_sum
#print axioms SparseHalfSuite.Census.trial_price
#print axioms SparseHalfSuite.Census.bound_real
