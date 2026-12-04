import Main_CollectiveEnergy
open Finset R3Spectral
namespace SparseHalfSuite.Cuts.Collective
open Minimum PathStructure
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

/-- The selected original graph maximizes the tilted objective over all
triangle-free graphs of the same order at the indicated capacities. -/
def MaxAt (E : I→I→Prop) (w : V I) (i i₀ slope : ℝ) : Prop :=
  ∀ R : I→I→Prop, Symmetric R → Irreflexive R → TriangleFree R →
    ∀ C : Finset I, (∀ D,cutMass R w C≤cutMass R w D) →
      beta (adjacency R) w-slope*max 0 (cutMass R w C-i₀)≤beta (adjacency E) w-slope*max 0 (i-i₀)

theorem tilted_loss {v v' i i' H i₀ slope : ℝ} (lam : 0≤slope) (g : i₀≤ i) (drop : i'≤ i-H)
    (sel : v'-slope*max 0 (i'-i₀)≤v-slope*max 0 (i-i₀)) :
    v'+slope*min H (i-i₀)≤v := by
  rw [max_eq_right (sub_nonneg.mpr g)] at sel
  have cap := mul_le_mul_of_nonneg_left (max_le_max_left 0 (show i'-i₀≤ i-i₀-H by linarith only [drop])) lam
  rcases le_total H (i-i₀) with small|large
  · rw [min_eq_left small];rw [max_eq_right (sub_nonneg.mpr small)] at cap;linarith only [cap,sel]
  · rw [min_eq_right large];rw [max_eq_left (sub_nonpos.mpr large)] at cap;linarith only [cap,sel]

theorem collective_exchange (E : I→I→Prop) (sym : Symmetric E) (ir : Irreflexive E) (tf : TriangleFree E)
    {w : V I} (hw : capacities w) (S : Finset I) (J : Set I) (a : I)
    (ax : a∈S) (disj : ∀ b∈J,b∉S) (ind : ∀ b∈J,∀ c∈J,¬E b c) (non : ∀ b∈J,¬E a b)
    {i₀ slope : ℝ} (lam : 0≤slope) (g : i₀≤cutMass E w S)
    (sel : MaxAt E w (cutMass E w S) i₀ slope) :
    let B:=Graph E (↑S) J a
    let H:=mass (Delete E (↑S) J a) w
    let gap:=slope*min H (cutMass E w S-i₀)
    Symmetric B ∧ Irreflexive B ∧ TriangleFree B ∧ beta (adjacency B) w+gap≤beta (adjacency E) w ∧
    ∃ f∈halves w, energy (adjacency B) f=beta (adjacency B) w ∧
      ∀ h∈halves w, energy (adjacency B) h=beta (adjacency B) w →
      energy (adjacency E) h-beta (adjacency E) w+gap≤mass (Delete E (↑S) J a) h-mass (Star J a) h := by
  classical
  intro B H gap
  obtain ⟨sy,li,tr⟩:=graph_safe E (↑S) J a sym ir tf ax disj ind
  obtain ⟨C,_,mc⟩:=Finset.exists_min_image (univ : Finset (Finset I)) (cutMass B w) univ_nonempty
  have minC U : cutMass B w C≤cutMass B w U := mc U (mem_univ _)
  have pay:=(energy_difference E S J a sym ax disj non w).2
  have bound:=tilted_loss lam g ((minC S).trans pay.le) (sel B sy li tr C minC)
  obtain ⟨f,box,ef,_⟩:=optimum (adjacency B) hw
  refine ⟨sy,li,tr,bound,f,box,?_,?_⟩
  · exact ef
  · intro h _ opt
    have bill:=(energy_difference E S J a sym ax disj non h).1
    rw [←mass_eq,←mass_eq] at bill
    change energy (adjacency E) h-energy (adjacency B) h=_ at bill
    rw [opt] at bill;linarith only [bill,bound]
end
end SparseHalfSuite.Cuts.Collective
#print axioms SparseHalfSuite.Cuts.Collective.tilted_loss
#print axioms SparseHalfSuite.Cuts.Collective.collective_exchange
