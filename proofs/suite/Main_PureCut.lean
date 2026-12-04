import Main_CutMoments
import R4_WeightedCut
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def splitBill (A : M I) (w f : V I) := energy A f+energy A (fun i=>w i-f i)

theorem split_move (A : M I) (sy : symm A) (v : I) (loop : A v v=0) (w f : V I) (t : ℝ) :
    splitBill A w (fun i=>f i+t*atom v i)=splitBill A w f+t*(row A f v-row A (fun i=>w i-f i) v) := by
  have comp : (fun i=>w i-(f i+t*atom v i))=(fun i=>(w i-f i)+(-t)*atom v i) := by funext i;ring
  unfold splitBill;rw [comp,one_site_shift sy v loop,one_site_shift sy v loop];ring

theorem purify_sites (A : M I) (sy : symm A) (diag : ∀ i,A i i=0)
    (w : V I) (P : Finset I) (f : V I) (box : ∀ i,0≤f i ∧ f i≤w i) :
    ∃ g : V I,(∀ i,0≤g i ∧ g i≤w i) ∧ (∀ i∈P,g i=0 ∨ g i=w i) ∧
      (∀ i∉P,g i=f i) ∧ splitBill A w g≤splitBill A w f := by
  induction P using Finset.induction_on generalizing f with
  | empty => exact ⟨f,box,by simp,by simp,le_rfl⟩
  | insert i P fresh ih =>
    obtain ⟨g,gb,extreme,fixed,cheap⟩ := ih f box
    let d := row A g i-row A (fun j=>w j-g j) i
    let t := if 0≤d then -g i else w i-g i
    let h j := g j+t*atom i j
    have old {j} (ne : j≠i) : h j=g j := by simp [h,atom,ne]
    have saturation : h i=0 ∨ h i=w i := by by_cases pos : 0≤d <;> simp [h,atom,t,pos]
    have tcheap : t*d≤0 := by
      by_cases pos : 0≤d
      · rw [show t= -g i from if_pos pos];exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (gb i).1) pos
      · rw [show t=w i-g i from if_neg pos];exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (gb i).2) (le_of_not_ge pos)
    refine ⟨h,fun j=>?_,fun j mem=>?_,fun j outside=>?_,?_⟩
    · by_cases eq : j=i
      · subst j;rcases saturation with z|z <;> rw [z] <;> exact ⟨by linarith [(gb i).1,(gb i).2],by linarith [(gb i).1,(gb i).2]⟩
      · rw [old eq];exact gb j
    · rcases mem_insert.mp mem with rfl|inP
      · exact saturation
      · rw [old (fun eq=>fresh (eq ▸ inP))];exact extreme j inP
    · have ne := (not_or.mp (mt mem_insert.mpr outside)).1
      rw [old ne];exact fixed j (fun mem=>outside (mem_insert_of_mem mem))
    · have eq := split_move A sy i (diag i) w g t
      change splitBill A w h=splitBill A w g+t*d at eq
      linarith only [eq,tcheap,cheap]

theorem minimum_from_split (A : M I) (tf : R4Sphere.TF A) {w : V I} (hw : capacities w) {c : ℝ}
    (input : R4Rounding.HasSplit A c w) :
    ∃ s : Finset I,(∀ t,insideCost A w s≤ insideCost A w t) ∧ insideCost A w s≤c ∧
      (∑ i,shore w s i)≤1/2 := by
  classical
  obtain ⟨f,box,paid⟩ := input
  obtain ⟨g,_,corner,_,low⟩ := purify_sites A tf.symmetry tf.diagonal w univ f box
  let t := univ.filter (fun i=>g i=w i)
  have gval : shore w t=g := by
    funext j;by_cases full : g j=w j
    · simp [t,shore,full]
    · have z := (corner j (mem_univ _)).resolve_right full
      simp only [shore,show j∉t by simpa [t] using full,if_false,z]
  have comp : shore w tᶜ=(fun j=>w j-g j) := by
    funext j;have eq := congrFun (shore_decomposition w t) j;rw [gval] at eq;linarith
  have ok : insideCost A w t≤c := by
    unfold insideCost;rw [gval,comp];exact low.trans paid
  obtain ⟨s,_,small⟩ := exists_min_image (univ : Finset (Finset I)) (insideCost A w) ⟨t,mem_univ _⟩
  have minimal q := small q (mem_univ _)
  have budget := (minimal t).trans ok
  by_cases side : (∑ i,shore w s i)≤1/2
  · exact ⟨s,minimal,budget,side⟩
  · have eq : insideCost A w sᶜ=insideCost A w s := by simp [insideCost,add_comm]
    have sum := sum_congr (s₁:=univ) rfl (fun i _=>congrFun (shore_decomposition w s) i)
    simp only [sum_add_distrib,hw.2] at sum
    exact ⟨sᶜ,fun q=>eq.trans_le (minimal q),eq.trans_le budget,by linarith⟩

theorem minimum_from_unweighted (A : M I) (tf : R4Sphere.TF A) {w : V I} (hw : capacities w) {c : ℝ}
    (input : R4Rounding.LargeCut c) :
    ∃ s : Finset I,(∀ t,insideCost A w s≤ insideCost A w t) ∧ insideCost A w s≤c ∧
      (∑ i,shore w s i)≤1/2 := by
  exact minimum_from_split A tf hw (R4Rounding.realSplit A tf c input w hw)
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.split_move
#print axioms SparseHalfSuite.Cuts.purify_sites
#print axioms SparseHalfSuite.Cuts.minimum_from_unweighted

#print axioms SparseHalfSuite.Cuts.minimum_from_split
