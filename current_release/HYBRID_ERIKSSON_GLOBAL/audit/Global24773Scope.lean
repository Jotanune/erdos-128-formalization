import RegionalUP
import Global24773H6
import Global24773H3

namespace HybridEriksson

/-- A union of two neighborhoods partitions as full first shore and the second minus the first.
Only symmetry and the independent-neighborhood consequence of triangle-freeness are needed. -/
theorem two_neighborhoods_are_bipartite {V : Type*} (A : V → V → Prop)
    (tf : ∀ r x y, A r x → A r y → ¬ A x y) (r s : V) :
    ∃ B C : V → Prop, (∀ v, (A r v ∨ A s v) ↔ B v ∨ C v) ∧
       (∀ v, ¬ (B v ∧ C v)) ∧ (∀ x y, B x → B y → ¬ A x y) ∧
       (∀ x y, C x → C y → ¬ A x y) := by
  classical
  refine ⟨A r, fun v => A s v ∧ ¬ A r v, ?_, ?_, tf r, ?_⟩
  · intro v
    by_cases h : A r v <;> simp [h]
  · intro v h
    exact h.2.2 h.1
  · intro x y hx hy
    exact tf s x y hx.1 hy.1

theorem applyH6 {h C M : ℝ} (hM : 0 ≤ M) (hcap : M ≤ (1/2:ℝ)-8*(24773/1000000))
    (h0 : 0 ≤ h) (h1 : h < 1)
    (fill : 2*(24773/1000000)*((1/2:ℝ)+(1/2)*h)*h^2*(1+h) ≤ (1-h)*(C+M*h/2)) :
    0 ≤ C+M/2*(-h+(1480747023/1493633024:ℝ)/(2*(1/12))*(-h-1/12)^2) := by
  apply improved_negative_branch (R := (1/2:ℝ)-8*(24773/1000000)) (b := 24773/1000000)
    (w := 1/2) (k := 1/2) (l := 1/12) (by norm_num) hM hcap (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h0 h1 fill
  convert Global24773H6.regional_example_valid h h0 (le_of_lt h1) using 1
  unfold Global24773H6.regionalExample
  ring

theorem applyH3 {h C M : ℝ} (hM : 0 ≤ M) (hcap : M ≤ (1/2:ℝ)-8*(24773/1000000))
    (h0 : 0 ≤ h) (h1 : h < 1)
    (fill : 2*(24773/1000000)*((1/2:ℝ)+(1/2)*h)*h^2*(1+h) ≤ (1-h)*(C+M*h/2)) :
    0 ≤ C+M/2*(-h+(2054801055/2077308928:ℝ)/(2*(1/10))*(-h-1/10)^2) := by
  apply improved_negative_branch (R := (1/2:ℝ)-8*(24773/1000000)) (b := 24773/1000000)
    (w := 1/2) (k := 1/2) (l := 1/10) (by norm_num) hM hcap (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) h0 h1 fill
  convert Global24773H3.regional_example_valid h h0 (le_of_lt h1) using 1
  unfold Global24773H3.regionalExample
  ring

end HybridEriksson

#print axioms HybridEriksson.two_neighborhoods_are_bipartite
#print axioms HybridEriksson.applyH6
#print axioms HybridEriksson.applyH3
