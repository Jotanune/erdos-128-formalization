import Bridge
open Lean.Grind
namespace SparseHalf
variable {R : Type} [Field R] {V : Type}

theorem mass_repaired (vs : List V) (w u : V → R) (k : R) :
    total vs (fun i => k*(w i*(1+u i))) =
      k*(total vs w+total vs (fun i => w i*u i)) := by
  induction vs with
  | nil => simp [total]; grind
  | cons i vs ih => simp only [total,ih]; grind

theorem mass_complement (vs : List V) (w f : V → R) :
    total vs (fun i => w i-f i)=total vs w-total vs f := by
  induction vs with
  | nil => simp [total]; grind
  | cons i vs ih => simp only [total,ih]; grind

theorem scale_energy (es : List (V × V)) (k : R) (f : V → R) :
    energy es (fun i => k*f i)=k*k*energy es f := by
  induction es with
  | nil => simp [energy,edgeSum,total]; grind
  | cons e es ih => simp only [energy,edgeSum,total] at ih ⊢; grind

theorem repair_physical [LinearOrder R] [Ring.IsOrdered R] (vs : List V)
    (es : List (V × V)) (w u : V → R) (m k : R)
    (mass : total vs w=1) (mean : total vs (fun i => w i*u i)=m)
    (hu : ∀ i, -1 ≤ u i ∧ u i ≤ 1) (hw : ∀ i, 0 ≤ w i)
    (hm : 0 ≤ m) (hk : k*(2*(1+m))=1) (k0 : 0 ≤ k) :
    ∃ f : V → R, (total vs f+total vs f=1) ∧ (∀ i, 0 ≤ f i ∧ f i ≤ w i) ∧
      8*(1+m)*(1+m)*energy es f ≤ signless es w u + defect es w u + 4*m*energy es w := by
  let f := fun i => k*(w i*(1+u i))
  have massf : total vs f+total vs f=1 := by
    unfold f; rw [mass_repaired,mass,mean]; grind
  have box : ∀ i, 0 ≤ f i ∧ f i ≤ w i := by
    intro i
    obtain ⟨hl,hh⟩ := hu i
    have low := IntModule.IsOrdered.add_le_right (1:R) hl
    have pos : 0 ≤ 1+u i := by
      calc
        (0:R) = 1+ -1 := by grind
        _ ≤ _ := low
    have upper : 1+u i ≤ 2*(1+m) := by
      have step := sum_bounds (IntModule.IsOrdered.add_le_right (1:R) hh) (sum_bounds hm hm)
      calc
        _ = 1+u i+(0+0) := by grind
        _ ≤ _ := step
        _ = _ := by grind
    constructor
    · exact Ring.IsOrdered.mul_nonneg k0 (Ring.IsOrdered.mul_nonneg (hw i) pos)
    · calc
        _ ≤ k*(w i*(2*(1+m))) := Ring.IsOrdered.mul_le_mul_of_nonneg_left
          (Ring.IsOrdered.mul_le_mul_of_nonneg_left upper (hw i)) k0
        _ = w i*(k*(2*(1+m))) := by grind
        _ = w i := by rw [hk]; grind
  have scaled (v : V → R) :
      8*(1+m)*(1+m)*energy es (fun i => k*v i)=2*energy es v := by
    rw [scale_energy]
    calc
      _ = 2*(k*(2*(1+m)))*(k*(2*(1+m)))*energy es v := by grind
      _ = _ := by rw [hk]; grind
  rcases repair_select es w u m hm with hp | hn
  · exact ⟨f,massf,box, by unfold f; rw [scaled]; exact hp⟩
  · refine ⟨fun i => w i-f i, ?_, ?_, ?_⟩
    · rw [mass_complement,mass]; grind
    · intro i
      obtain ⟨hl,hh⟩ := box i
      have a := IntModule.IsOrdered.add_le_left hh (-f i)
      have b := IntModule.IsOrdered.add_le_left hl (w i-f i)
      constructor
      · calc
          (0:R) = f i+ -f i := by grind
          _ ≤ _ := a
          _ = _ := by grind
      · calc
          _ = 0+(w i-f i) := by grind
          _ ≤ _ := b
          _ = _ := by grind
    · have hfun : (fun i => w i-f i) = (fun i => k*(w i*(1+2*m-u i))) := by
        funext i
        unfold f
        calc
          _ = w i*(k*(2*(1+m)))-k*(w i*(1+u i)) := by rw [hk]; grind
          _ = _ := by grind
      rw [hfun,scaled]
      exact hn

#print axioms repair_physical
end SparseHalf
