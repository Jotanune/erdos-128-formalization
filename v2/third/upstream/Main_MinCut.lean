import Main_Core
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def shore (w : V ι) (s : Finset ι) (i : ι) : ℝ := if i∈s then w i else 0
def insideCost (A : M ι) (w : V ι) (s : Finset ι) :=
  energy A (shore w s) + energy A (shore w sᶜ)

theorem one_site_shift {A : M ι} (hs : symm A) (v : ι) (hd : A v v=0) (f : V ι)
    (k : ℝ) : energy A (fun i=> f i+k*atom v i)=energy A f+k*row A f v := by
  have h := R4Rounding.splitCost A hs f (atom v) 1 k
  rw [show R4Rounding.cost A (atom v)=0 from atom_cost A v hd, form_symm hs f (atom v),atom_row] at h
  simpa only [one_mul,one_pow,mul_zero,add_zero] using h

theorem flip_cost {A : M ι} (hs : symm A) {v : ι} (hd : A v v=0)
    (w : V ι) {s : Finset ι} (hv : v∉s) :
    insideCost A w (insert v s)-insideCost A w s =
    w v*(row A (shore w s) v-row A (shore w sᶜ) v) := by
  classical
  have ineq : shore w (insert v s) = fun i=>shore w s i+w v*atom v i := by
    funext i; by_cases eq : i=v
    · subst i; simp [shore,atom,hv]
    · simp [shore,atom,eq]
  have out : shore w (insert v s)ᶜ = fun i=>shore w sᶜ i+(-w v)*atom v i := by
    funext i; by_cases eq : i=v
    · subst i; simp [shore,atom,hv]
    · simp [shore,atom,eq]
  unfold insideCost
  rw [ineq,out,one_site_shift hs v hd,one_site_shift hs v hd]
  ring

theorem mincut_crossing {A : M ι} (hs : symm A) {v : ι} (hd : A v v=0)
    {w : V ι} {s : Finset ι} (hv : v∉s) (positive : 0<w v)
    (minimal : ∀ t, insideCost A w s ≤ insideCost A w t) :
    row A w v ≤ 2*row A (shore w s) v := by
  have diff := flip_cost hs hd w hv
  have nonneg : 0≤w v*(row A (shore w s) v-row A (shore w sᶜ) v) := by
    rw [←diff];exact sub_nonneg.mpr (minimal _)
  have orient := nonneg_of_mul_nonneg_right nonneg positive
  have split : row A w v=row A (shore w s) v+row A (shore w sᶜ) v := by
    simp only [row,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : i∈s <;> simp [shore,h]
  linarith

theorem physical_floor {A : M ι} (hs : symm A) (h0 : ∀ i j,0≤A i j) {v : ι} (hd : A v v=0)
    {w : V ι} (hw : capacities w) (hm : ∀ p,capacities p → beta A p≤beta A w)
    (positive : 0<w v) {s : Finset ι} (hv : v∉s)
    (minimal : ∀ t, insideCost A w s ≤ insideCost A w t)
    {T x : ℝ} (thresh : T≤beta A w) (hx : 0<x) :
    4*T≤row A w v ∧ 2*T/x≤row A (shore w s) v/x := by
  have deg := maximizer_degree_floor hs h0 hw hm v hd positive
  have cross := mincut_crossing hs hd hv positive minimal
  exact ⟨by linarith,(div_le_div_iff_of_pos_right hx).mpr (by linarith)⟩
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.one_site_shift
#print axioms SparseHalfSuite.Cuts.flip_cost
#print axioms SparseHalfSuite.Cuts.mincut_crossing
#print axioms SparseHalfSuite.Cuts.physical_floor
