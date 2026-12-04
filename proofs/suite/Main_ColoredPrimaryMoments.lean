import Main_ColoredPrimaryPorts
import Main_ColoredFrozenContext
import Main_ColoredFamilyPrice
open Finset R3Spectral
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open Cuts MaskCode IntegerLedger PentagonGluing

def Primitive.scale : Primitive→Int
  | .one=>1 | .base _=>80000 | .geo _ _=>4 | .simple _=>50000000 | _=>0

theorem plain_factor (a:Axis) (ha:a∈axes0) (j:Nat) (fit:j<a.width):
    a.offset+j<23715 ∧ primaryFactor (a.offset+j)*a.divisor=720*a.primitive.scale:=by
  have check:=plain_geometry
  simp only [plainGeometry,Bool.and_eq_true] at check
  have elem:=(bounded_iff _ _).mp (List.all_eq_true.mp check.2 a ha) j fit
  simpa only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Primitive.scale] using elem

noncomputable def surveyed {K:Type} [Fintype K] (π:V K) (col:K→Column) {n:Nat} (j:Fin n):ℝ:=
  average π (fun k=>(incidence j (col k):ℝ))

theorem CutInstance.plain_port {I:Type} [Fintype I] [DecidableEq I] {E:I→I→Prop} [DecidableRel E]
    {S:Finset I} {w:V I} {x z L:ℝ} {i:Fin 17} (h:CutInstance i E S w x z L) (col:Fin 1031→Column)
    (check:∀ k,primaryCheck (col k) (archive.plain k)=true) (a:Axis) (ha:a∈axes0) (j:Nat) (fit:j<a.width)
    (F:ColourSix→ℝ) (nz:a.primitive.scale≠0)
    (realizes:∀ v,(incidence (a.offset+j) (primaryLabel v):ℝ)=(a.primitive.scale:ℝ)*F v):
    extendedField (surveyed (typeMass (sample w 6) (archive.owner ∘ drawType E S w)) col (n:=23715)) (a.offset+j)/(a.divisor:ℝ)=
    average (sample w 6) (fun u=>F (observation E S u)):=by
  obtain ⟨bound,factor⟩:=plain_factor a ha j fit
  simp only [extendedField,bound,dif_pos,surveyed]
  have pay k:=primary_field_price (col k) (archive.plain k) (check k) bound F a.primitive.scale a.divisor nz factor realizes
  rw [←(chosen_prices E h.symmetry h.loopless h.triangleFree S w h.probability).2.2.2.1 F]
  simp_rw [←pay]
  simp only [div_eq_mul_inv,mul_comm _ (a.divisor:ℝ)⁻¹,avg_scale]

theorem CutInstance.base_port_price {I:Type} [Fintype I] [DecidableEq I] {E:I→I→Prop} [DecidableRel E]
    {S:Finset I} {w:V I} {x z L:ℝ} {i:Fin 17} (h:CutInstance i E S w x z L) (col:Fin 1031→Column)
    (check:∀ k,primaryCheck (col k) (archive.plain k)=true) (a:Axis) (ha:a∈axes0) (j:Nat) (fit:j<a.width)
    (r:Fin 28) (name:a.primitive=.base r):
    extendedField (surveyed (typeMass (sample w 6) (archive.owner ∘ drawType E S w)) col (n:=23715)) (a.offset+j)/(a.divisor:ℝ)=
    average (sample w 6) (fun u=>let v:=observation E S u;flagGate baseAtlas r j v*(baseValue r v:ℝ)/80000):=by
  apply h.plain_port col check a ha j fit (fun v=>flagGate baseAtlas r j v*(baseValue r v:ℝ)/80000) (by simp [name,Primitive.scale])
  intro v
  rw [base_port v a ha r name j fit,name]
  by_cases eq:baseAtlas.selectedFlag v r=some j <;> simp [flagGate,eq,Primitive.scale]
  ring

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.plain_factor
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.plain_port
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.CutInstance.base_port_price
