import Main_ColoredSmallOrbitData
import Main_ColoredHistogramLaw
open Finset
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger

theorem lower_words_price {n:Nat} (s:SmallAtlas n) (hn:0<n) (ps:s.perms hn=true)
    (rk:rankCheck s hn=true) {α:Type} (fs:List α) (num:α→AuxMask n→Int)
    (a:AuxMask n) (j:Nat) (hj:j<fs.length):
    (incidence j (smallWords s hn (fieldList fs num) a):ℝ)/(n.factorial:ℝ)=
      auxMean (fun v=>(num fs[j] v:ℝ)) a:=by
  simp only [smallWords,incidence_flatMap]
  have point (q:Nat):
      incidence j (fieldList fs num (auxPull a (s.fwd hn q)))=num fs[j] (auxPull a (s.fwd hn q)):=by
    simpa only [fieldList,Nat.zero_add] using sparse_value (fun t=>num t (auxPull a (s.fwd hn q))) fs j hj 0
  simp_rw [point]
  rw [range_sum,lower_enumeration_mean s hn ps rk]
  apply congrArg (fun x:ℝ=>x/n.factorial)
  push_cast
  let price (q:Nat):ℝ:=(num fs[j] (auxPull a (s.fwd hn q)):ℝ)
  change (∑ q∈range n.factorial,price q)=∑ q:Fin n.factorial,price q.val
  exact (Fin.sum_univ_eq_sum_range price n.factorial).symm

theorem scaled_incidence (j:Nat) (col:Column) (g:Nat→Int):
    incidence j (col.map (fun p=>(p.1,p.2*g p.1)))=incidence j col*g j:=by
  induction col with
  | nil=>simp [incidence]
  | cons p tail ih=>
    rcases p with ⟨k,v⟩
    by_cases h:k=j
    · subst k;simp [incidence,List.map_map,Function.comp_def,Int.add_mul] at ih ⊢;exact ih
    · simp [incidence,List.map_map,Function.comp_def,h] at ih ⊢;exact ih

theorem lower_scale_ratio (raw d words:Int) (num:Nat) (mean:ℝ) (npos:0<num) (dpos:0<d)
    (div:d∣(num:ℤ)*23500000) (price:raw*((num:ℤ)*23500000/d)=words)
    (cost:(words:ℝ)/num=mean):(raw:ℝ)/d=mean/23500000:=by
  let f:Int:=(num:ℤ)*23500000/d
  have product:(f:ℝ)*(d:ℝ)=(num:ℝ)*23500000:=by exact_mod_cast Int.ediv_mul_cancel div
  have scale:(raw:ℝ)*(f:ℝ)=(words:ℝ):=by exact_mod_cast price
  have nz:(num:ℝ)≠0:=by exact_mod_cast npos.ne'
  have dz:(d:ℝ)≠0:=by exact_mod_cast dpos.ne'
  have mean_eq:(words:ℝ)=mean*(num:ℝ):=(div_eq_iff nz).mp cost
  apply (div_eq_div_iff dz (by norm_num:(23500000:ℝ)≠0)).mpr
  apply mul_right_cancel₀ nz
  linear_combination (norm := ring_nf) (raw:ℝ)*(-product)+(d:ℝ)*(scale+mean_eq)

theorem projection_count {n:Nat} (s:SmallAtlas n) (hn:0<n) {α:Type} (fs:List α) (num:α→AuxMask n→Int)
    (t:LowerTable) (k:Nat) (hk:k<t.cols.size) (j:Nat) (hj:j<fs.length)
    (ok:smallRowCheck s hn fs num k t=true):
    incidence j t.cols[k]*(((n.factorial*23500000:Nat):Int)/atW t.rowDiv j)=
    incidence j (smallWords s hn (fieldList fs num) (s.rep k)):=by
  simp only [smallRowCheck,getElem?_pos t.cols k hk,beq_iff_eq] at ok
  have look:=congrArg (fun z:Weights=>atW z j) ok
  simp only [histogram_at _ _ hj] at look
  exact (scaled_incidence j t.cols[k] (fun k=>((n.factorial*23500000:Nat):Int)/atW t.rowDiv k)).symm.trans look

theorem projection_scale {n:Nat} (s:SmallAtlas n) (hn:0<n) {α:Type} (fs:List α) (num:α→AuxMask n→Int)
    (t:LowerTable) (ok:smallTableCheck s hn fs num (some t)=true) (j:Nat) (hj:j<fs.length):
    0<atW t.rowDiv j ∧ atW t.rowDiv j∣(n.factorial:Int)*23500000:=by
  simp only [smallTableCheck,Bool.and_eq_true,beq_iff_eq] at ok
  have cap:j<t.rowDiv.size:=by rw [ok.1.1.2];exact hj
  have den:=Array.all_eq_true.mp ok.1.2 j cap
  simpa only [Bool.and_eq_true,decide_eq_true_eq,atW,getElem?_pos t.rowDiv j cap,Option.getD_some] using den

/-- Each denominator is checked separately against the primitive's actual scale. -/
theorem projection_field_price {n:Nat} (s:SmallAtlas n) (hn:0<n) (ps:s.perms hn=true)
    (rk:rankCheck s hn=true) {α:Type} (fs:List α) (num:α→AuxMask n→Int)
    (t:LowerTable) (ok:smallTableCheck s hn fs num (some t)=true)
    (k:Nat) (hk:k<t.cols.size) (j:Nat) (hj:j<fs.length):
    ((incidence j t.cols[k]:Int):ℝ)/(atW t.rowDiv j:ℝ)=
      auxMean (fun v=>(num fs[j] v:ℝ)) (s.rep k)/23500000:=by
  obtain ⟨dpos,div⟩:=projection_scale s hn fs num t ok j hj
  have count:=projection_count s hn fs num t k hk j hj (small_table_entries s hn fs num ok hk).2.2.2
  exact lower_scale_ratio _ _ _ n.factorial _ (Nat.factorial_pos _) dpos div
    (by simpa only [Nat.cast_mul,Nat.cast_ofNat] using count)
    (lower_words_price s hn ps rk fs num (s.rep k) j hj)
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.lower_words_price
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.scaled_incidence
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.lower_scale_ratio
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.projection_count
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.projection_scale
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.projection_field_price
