import Main_ColoredSeparatedPrices
import Main_ColoredSampledMoves
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger Minimum PentagonGluing

variable {I:Type} [Fintype I] [DecidableEq I] {E:I→I→Prop} [DecidableRel E]
variable {S:Finset I} {w:V I} {x z L:ℝ} {i:Fin 17}

theorem anchor_site (E:I→I→Prop) [DecidableRel E] (S:Finset I) (j:Nat) (u:Fin 6→I) (k:Fin 6):
    let v:=observation E S u
    basePhysical ⟨20+k.val,by omega⟩ j v=markSmall E S 3 j (dropSite (dropSite u))*
      (anchorNumerator k (v.2 0 4) (v.1 4) (v.2 0 5) (v.1 5) (v.2 4 5):ℝ)/80000:=by
  intro v
  let r:Fin 28:=⟨20+k.val,by omega⟩
  have shape:baseFlags r=3:=by fin_cases k <;> rfl
  have four:firstFour r:=by unfold firstFour;rw [shape];decide
  have num:baseValue r v=anchorNumerator k (v.2 0 4) (v.1 4) (v.2 0 5) (v.1 5) (v.2 4 5):=by fin_cases k <;> rfl
  change flagGate baseAtlas r j (observation E S u)*(baseValue r v:ℝ)/80000=_
  rw [gate_four E S r four,shape,num]

theorem CutInstance.sample_anchor (h:CutInstance i E S w x z L) (j:Nat) (choice:Fin 4):
    0≤priceOn allOperands ((Formula.anchor choice).coeff i) (sampled E S w j):=by
  rw [anchor_bill]
  let b:=archiveCutPrice i
  let q:=anchorQuotas b.region.xl b.region.xh choice
  let r:AnchorPrice:=⟨b.region.xl,b.region.xh,choice,anchorWeights q.1 q.2⟩
  have valid:b.check=true:=(low_shore_certificates i).1
  simp only [CutPrices.check,decide_eq_true_eq] at valid
  have ck:r.check=true:=by
    simp only [AnchorPrice.check,decide_eq_true_eq]
    exact ⟨by change 0≤b.region.xl;linarith only [valid.1],
      by change b.region.xh≤1/2;linarith only [valid.2.1],fun _=>rfl⟩
  let m:=markSmall E S 3 j (n:=4)
  have pay:=r.physical ck E S w h.probability h.bad (h.mass.symm▸(h.clipped.membership 0).1)
    (h.mass.symm▸(h.clipped.membership 0).2) m (mark_positive E S 3 j)
  change 0≤∑ k:Fin 6,(r.prices k:ℝ)*average (sample w 6) (fun u=>basePhysical ⟨20+k.val,by omega⟩ j (observation E S u))
  simp_rw [←avg_scale]
  rw [←avg_sum]
  convert pay using 2;funext u
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [anchor_site E S j u k]
  change (r.prices k:ℝ)*(m (dropSite (dropSite u))*(_ :ℝ)/80000)=m (dropSite (dropSite u))*((r.prices k:ℝ)*((_ :ℝ)/80000))
  simp only [observation]
  ring
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.anchor_site
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.sample_anchor
