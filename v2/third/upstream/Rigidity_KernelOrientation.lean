import Rigidity_KernelDecomposition

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {X T : Type} [MeasurableSpace X]

theorem flip_no_fixed (ν : Measure X) (positive : ν univ ≠ 0) (t : Trace ν) : flipTrace ν t ≠ t := by
  induction t using Quotient.inductionOn with
  | _ s =>
    intro h
    have eq : s.valᶜ =ᵐ[ν] s.val := Quotient.exact h
    have impossible : ∀ᵐ _ ∂ν, False := eq.mono fun x e => by
      have neg : (x ∉ s.val) ↔ x ∈ s.val := Iff.of_eq e
      by_cases hx : x ∈ s.val
      · exact (neg.mpr hx) hx
      · exact hx (neg.mp hx)
    exact positive (by simpa [ae_iff] using impossible)

theorem flip_closed {μ : Measure X} {r : X → T} {F : T → T} (inv : Function.Involutive F) {t : T}
    (h : t ∈ pairedRows μ r F) : F t ∈ pairedRows μ r F := by
  exact ⟨h.2,by change F (F t) ∈ positiveRows μ r; rw [inv];exact h.1⟩

/-- A tie between equal positive fibre masses is settled by a countable enumeration.
The two representatives give a bijection, not a choice on almost-everywhere roots. -/
theorem orient_pairs [Countable T] (F : T → T) (inv : Function.Involutive F) (apart : ∀ t, F t ≠ t)
    (w : T → ℝ) :
    ∃ (S : Set T) (e : S ⊕ S ≃ T),
      (∀ j : S, e (.inl j) = j.val ∧ e (.inr j) = F j.val ∧ w j.val ≤ w (F j.val)) := by
  classical
  letI := Encodable.ofCountable T
  let S := {t : T | w t < w (F t) ∨ (w t = w (F t) ∧ Encodable.encode t < Encodable.encode (F t))}
  have split (t : T) : F t ∈ S ↔ t ∉ S := by
    have code : Encodable.encode t ≠ Encodable.encode (F t) := fun h => apart t (Encodable.encode_injective h).symm
    change (w (F t)<w (F (F t)) ∨ (w (F t)=w (F (F t)) ∧ Encodable.encode (F t)<Encodable.encode (F (F t)))) ↔
      ¬ (w t<w (F t) ∨ (w t=w (F t) ∧ Encodable.encode t<Encodable.encode (F t)))
    rw [inv t]
    rcases lt_trichotomy (w t) (w (F t)) with lt|eq|gt
    · simp [lt,lt.ne,lt.ne',not_lt.mpr lt.le]
    · simp [eq,lt_iff_le_and_ne,code,Ne.symm code]
    · simp [gt,gt.ne,gt.ne',not_lt.mpr gt.le]
  let g : S ⊕ S → T := Sum.elim Subtype.val (fun j => F j.val)
  let toSide (t : T) : S ⊕ S :=
    if h : t ∈ S then .inl ⟨t,h⟩ else .inr ⟨F t,(split t).mpr h⟩
  have left : Function.LeftInverse toSide g := by
    rintro (j|j)
    · simp [toSide,g,j.property]
    · have n : F j.val ∉ S := fun h => (split j.val).mp h j.property
      simp [toSide,g,n,inv j.val]
  have right : Function.RightInverse toSide g := by
    intro t;by_cases h : t ∈ S <;> simp [toSide,g,h,inv t]
  let e : S ⊕ S ≃ T := ⟨g,toSide,left,right⟩
  exact ⟨S,e,fun j => ⟨rfl,rfl,j.property.elim le_of_lt (fun h => h.1.le)⟩⟩

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.flip_no_fixed
#print axioms SparseHalfSuite.Graphon.flip_closed
#print axioms SparseHalfSuite.Graphon.orient_pairs

