import Main_ColoredSampledProducts
import Main_ColoredSampledQuotas
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger Minimum PentagonGluing

def scalarSlot:PairKind→Fin 28
  | .one|.mass=>0 | .xx=>1 | .yy=>2 | .xy=>3 | .total=>4 | .internal=>6 | .large=>7 | .crossing=>8

theorem scalar_zero (r:CutPrices) (s:ScalarRow):scalarCoeffs r s .mass=0:=by cases s <;> simp [scalarCoeffs]

theorem scalar_regroup (c:PairKind→ℚ) (V:Fin 28→ℝ) (miss:c .mass=0):
    (∑ j:Fin 28,(((asScalar j).map (fun k=>c k/(if j=3 then 2 else 1))).getD 0:ℚ)*V j)=
    ∑ k:PairKind,(c k:ℝ)*(V (scalarSlot k)/(if k=.xy then 2 else 1)):=by
  rw [←pairKind_sum,←finite_list_price,←finite_list_price]
  simp [List.finRange,asScalar,kind,scalarSlot,miss]
  ring

theorem scalar_word (k:PairKind) (no:k≠.mass) (v:ColourSix):
    (baseValue (scalarSlot k) v:ℝ)/80000/(if k=.xy then 2 else 1)=(pairNumerator k (v.1 4) (v.1 5) (v.2 4 5):ℝ)/2:=by
  by_cases xy:k=.xy
  · subst k; norm_num [baseValue,scalarSlot]; ring
  · rw [if_neg xy]; cases k <;> first | contradiction | (norm_num [baseValue,scalarSlot]; ring)

theorem scalar_gate (k:PairKind):baseFlags (scalarSlot k)=0:=by cases k <;> rfl

theorem scalar_point {I:Type} [Fintype I] [DecidableEq I] (E:I→I→Prop) [DecidableRel E]
    (S:Finset I) (j:Nat) (u:Fin 6→I) (k:PairKind) (no:k≠.mass):
    basePhysical (scalarSlot k) j (observation E S u)/(if k=.xy then 2 else 1)=
    markSmall E S 0 j (dropSite (dropSite u))*geoSample (matrixOf E) S k (u 4,u 5):=by
  have four:firstFour (scalarSlot k):=by unfold firstFour;rw [scalar_gate];decide
  rw [basePhysical,gate_four E S _ four,scalar_gate,mul_div_assoc,mul_div_assoc,scalar_word k no]
  change _*((pairNumerator k (decide (u 4∈S)) (decide (u 5∈S)) (decide (E (u 4) (u 5))):ℝ)/2)=_
  rw [pair_numerator_exact E S k (u 4,u 5)]
  ring

theorem CutInstance.sample_scalar {I:Type} [Fintype I] [DecidableEq I] {E:I→I→Prop} [DecidableRel E]
    {S:Finset I} {w:V I} {x z L:ℝ} {i:Fin 17} (h:CutInstance i E S w x z L) (j:Nat) (f:ScalarRow):
    0≤priceOn allOperands ((Formula.scalar f).coeff i) (sampled E S w j):=by
  let b:=archiveCutPrice i
  let c:=scalarCoeffs b f
  let m:=markSmall E S 0 j (n:=4)
  have miss:c .mass=0:=scalar_zero _ _
  have pay:=(archived_flag_prices (matrixOf E) (Deletion.matrix_triangle E h.symmetry h.loopless h.triangleFree).symmetry
    w h.probability S b (List.getElem_mem _) h.mass h.right h.cross h.clipped).1 f m (mark_positive E S 0 j)
  rw [scalar_bill,scalar_regroup _ (fun k=>sampled E S w j (.base k)) miss]
  let μ:=sample w 6
  have part (k:PairKind):(c k:ℝ)*(sampled E S w j (.base (scalarSlot k))/(if k=PairKind.xy then 2 else 1))=
      average μ (fun u=>(c k:ℝ)*(m (dropSite (dropSite u))*geoSample (matrixOf E) S k (u 4,u 5))):=by
    by_cases excluded:k=.mass
    · subst k;simp [miss,average]
    · have value:(sampled E S w j (.base (scalarSlot k))/(if k=PairKind.xy then 2 else 1))=
          average μ (fun u=>m (dropSite (dropSite u))*geoSample (matrixOf E) S k (u 4,u 5)):=by
        unfold sampled
        change average μ (fun u=>basePhysical (scalarSlot k) j (observation E S u))/_=_
        symm
        calc
          _=average μ (fun u=>basePhysical (scalarSlot k) j (observation E S u)/(if k=PairKind.xy then 2 else 1)):=by
            congr 1;funext u;exact (scalar_point E S j u k excluded).symm
          _=average μ (fun u=>basePhysical (scalarSlot k) j (observation E S u))/_:=by
            simp only [div_eq_mul_inv];simp_rw [mul_comm _ (if k=PairKind.xy then (2:ℝ) else 1)⁻¹]
            rw [avg_scale]
      rw [value,avg_scale]
  change 0≤∑ k:PairKind,(c k:ℝ)*(sampled E S w j (.base (scalarSlot k))/(if k=PairKind.xy then 2 else 1))
  simp_rw [part];rw [←avg_sum]
  convert pay using 2;funext u
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  change (c k:ℝ)*(m (dropSite (dropSite u))*geoSample (matrixOf E) S k (u 4,u 5))=
    m (dropSite (dropSite u))*((c k:ℝ)*geoSample (matrixOf E) S k (u 4,u 5))
  ring
end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.scalar_zero
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.scalar_regroup
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.scalar_word
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.scalar_gate
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.scalar_point
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.sample_scalar
