import Main_ColoredSmallOrbitLaw
import Main_ColoredMeanLedger
open Finset
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open MaskCode IntegerLedger

/-- The nonnegative physical multipliers and the original rational prices
give literally the same charge on every marked extension. -/
theorem projection_numerator {n:Nat} (s:SmallAtlas n) (hn:0<n) (ps:s.perms hn=true)
    (rk:rankCheck s hn=true) {α:Type} (fs:List α) (num:α→AuxMask n→Int)
    (t:LowerTable) (ok:smallTableCheck s hn fs num (some t)=true) (weights prices:Weights)
    (mult common:Int) (good:projectionWeights weights t.rowDiv prices mult common=true)
    (k:Nat) (hk:k<t.cols.size):
    (∑ j:Fin fs.length,((atW weights j:ℝ)/mult)*(auxMean (fun v=>(num fs[j] v:ℝ)) (s.rep k)/23500000))=
      (dot prices t.cols[k]:ℝ)/common ∧ ∀ j:Fin fs.length,0≤(atW weights j:ℝ)/mult:=by
  obtain ⟨_,_,len,_⟩:=small_table_entries s hn fs num ok hk
  have all:=good
  simp only [projectionWeights,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at all
  have wm:0<mult:=all.1.1.1.1
  have wlen:weights.size=fs.length:=all.1.1.2.trans len
  have plen:prices.size=fs.length:=all.1.2.symm.trans wlen
  have item (j:Fin fs.length):0≤atW weights j ∧
        (atW prices j:ℝ)/common=((atW weights j:ℝ)/mult)/(atW t.rowDiv j:ℝ):=by
    have bw:j.val<weights.size:=wlen.symm▸j.isLt
    have z:=projection_weights good bw
    dsimp only at z
    constructor
    · simpa only [atW,getElem?_pos weights j.val bw,Option.getD_some] using z.1
    · unfold atW
      simpa only [getElem?_pos weights j.val bw,Option.getD_some,div_div] using z.2.2
  constructor
  · rw [finite_dot prices plen]
    push_cast
    conv_rhs => rw [div_eq_mul_inv,Finset.sum_mul]
    apply sum_congr rfl
    intro j _
    have field:auxMean (fun v=>(num fs[j] v:ℝ)) (s.rep k)/23500000=(incidence j t.cols[k]:ℝ)/(atW t.rowDiv j:ℝ):=
      (projection_field_price s hn ps rk fs num t ok k hk j.val j.isLt).symm
    rw [field]
    calc
      _ = ((atW weights j:ℝ)/mult/(atW t.rowDiv j:ℝ))*(incidence j t.cols[k]:ℝ):=by ring
      _ = _:=by rw [←(item j).2];ring
  · intro j
    exact div_nonneg (by exact_mod_cast (item j).1) (by exact_mod_cast wm.le)

theorem projection_envelope {n:Nat} (s:SmallAtlas n) (hn:0<n) (ps:s.perms hn=true)
    (rk:rankCheck s hn=true) {α:Type} (fs:List α) (num:α→AuxMask n→Int)
    (t:LowerTable) (ok:smallTableCheck s hn fs num (some t)=true) (weights prices tops:Weights)
    (mult common raw:Int) (off:Nat) (es:List Entry) (good:projectionWeights weights t.rowDiv prices mult common=true)
    (replay:projectionEntries off raw common tops t.owners t.cols prices=some es) (k:Nat) (hk:k<t.cols.size):
    (∑ j:Fin fs.length,((atW weights j:ℝ)/mult)*(auxMean (fun v=>(num fs[j] v:ℝ)) (s.rep k)/23500000))≤
      (atW tops (atN s.owner k):ℝ)/common:=by
  have own:=small_table_entries s hn fs num ok hk
  have use:k<t.owners.size:=by rw [←own.1,←own.2.1];exact hk
  have charge:=(projection_numerator s hn ps rk fs num t ok weights prices mult common good k hk).1
  have bound:=projection_fibre replay use
  rw [charge]
  simpa only [atW,atN,own.1,getElem?_pos t.owners k use,getElem?_pos t.cols k hk,Option.getD_some] using bound.2.2

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.projection_numerator
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.projection_envelope
