import Main_ColoredFamilyForm
open Finset
namespace SparseHalfSuite.ColoredCuts.FlagEncoder
open IntegerLedger

noncomputable def signaturePrice {n:Nat} (H:Fin n→ℝ) (j:Nat) (p:Signature):ℝ:=
  (p.2.2:ℝ)*(extendedField H (p.1.toNat+j)/(p.2.1:ℝ))

theorem signature_evaluation {n:Nat} (H:Fin n→ℝ) (j:Nat) (t:LinearTerm):
    signaturePrice H j (rawSignature t)=t.price H j:=by
  simp [signaturePrice,rawSignature,LinearTerm.price]

noncomputable def formulaBill {n:Nat} (H:Fin n→ℝ) (axes:List Axis) (idx:Fin 17) (f:Formula) (j:Nat):ℝ:=
  ((nonzeroAxes axes idx f).map (fun a=>(f.coeff idx a.primitive:ℝ)*(extendedField H (a.offset+j)/(a.divisor:ℝ)))).sum

theorem signed_row_identity {n:Nat} (H:Fin n→ℝ) (axes:List Axis) (idx:Fin 17) (f:Formula) (raw:List LinearTerm)
    (ok:checkedTerms axes idx f raw=true) (j:Nat):
    (raw.map (fun t=>t.price H j)).sum=formulaBill H axes idx f j:=by
  have pay:=((checked_coefficients axes idx f raw ok).map (signaturePrice H j)).sum_eq
  simpa [List.map_map,Function.comp_def,formulaBill,signaturePrice,rawSignature,LinearTerm.price,expectedSignature] using pay

theorem signed_flag_charge {n:Nat} (H:Fin n→ℝ) (axes:List Axis) (idx:Fin 17) (f:Formula) (raw:List LinearTerm)
    (ok:checkedTerms axes idx f raw=true) (flags:Column) (den:Int):
    (raw.map (fun t=>((t.entries den flags).map (entryValue H)).sum)).sum=
      (flags.map (fun a=>((a.2:ℝ)/den)*formulaBill H axes idx f a.1)).sum:=by
  rw [swap_charges]
  simp_rw [signed_row_identity H axes idx f raw ok]

theorem signed_flag_nonnegative {n:Nat} (H:Fin n→ℝ) (axes:List Axis) (idx:Fin 17) (f:Formula) (raw:List LinearTerm)
    (ok:checkedTerms axes idx f raw=true) (flags:Column) (den:Int) (pos:0<den) (weights:∀ a∈flags,0≤a.2)
    (valid:∀ a∈flags,0≤formulaBill H axes idx f a.1):
    0≤(raw.map (fun t=>((t.entries den flags).map (entryValue H)).sum)).sum:=by
  rw [signed_flag_charge H axes idx f raw ok]
  apply List.sum_nonneg
  intro u mem
  obtain ⟨e,he,rfl⟩:=List.mem_map.mp mem
  exact mul_nonneg (div_nonneg (by exact_mod_cast weights _ he) (by exact_mod_cast pos.le)) (valid _ he)

end SparseHalfSuite.ColoredCuts.FlagEncoder
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.signature_evaluation
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.signed_row_identity
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.signed_flag_charge
#print axioms SparseHalfSuite.ColoredCuts.FlagEncoder.signed_flag_nonnegative
