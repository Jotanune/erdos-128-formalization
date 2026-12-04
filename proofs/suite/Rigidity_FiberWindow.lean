import Rigidity_ModelChoice
import Inertia_Fibres
open Finset R3Spectral
namespace SparseHalfSuite.Deletion
open Cuts Minimum PathStructure DegreeReduction
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem stable_pair (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (ext : DiscreteCompletion) {w : V I} (hw : capacities w)
    (bad : 1/50≤beta (matrixOf E) w) (t : Finset I) (ind : Independent E t) : value w t≤2/5 := by
  by_contra! h
  by_cases big : 1/2≤value w t
  · have := large_independent hw t ind big;linarith
  · have b := completion_interior ext E sy ir tf hw t ind (by linarith) (le_of_not_ge big)
    have strict := mul_pos (sub_pos.mpr h) (show 0<value w t-1/10 by linarith)
    nlinarith only [strict,b,bad]

theorem core_window (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (tf : TriangleFree E) (ext : DiscreteCompletion) {w : V I} (hw : capacities w)
    (bad : 1/50≤beta (matrixOf E) w) (S : Finset I) (c : I→Fin 5)
    (edges : ∀ i∈S,∀ j∈S,E i j → linked (c i) (c j)) :
    let h := ∑ i,shore w Sᶜ i
    let s (j : Fin 5) := ∑ v,slice c (shore w S) j v
    (∀ i,1/5-h≤s i ∧ s i≤1/5+h) ∧ (∀ i,s i+s (i+3)≤2/5) := by
  let s (j : Fin 5) := ∑ v,slice c (shore w S) j v
  let h := ∑ i,shore w Sᶜ i
  have sliceEq k : slice c (shore w S) k=fiber w S c k := by
    funext v;by_cases g : v∈S <;> simp [slice,fiber,shore,g]
  have pair (p q : Fin 5) (d : p≠q) (non : ¬ linked p q) : s p+s q≤2/5 := by
    obtain ⟨ind,profile⟩ := two_fibers E w S c edges p q d (by simpa only [linked,not_or] using non)
    have bd := stable_pair E sy ir tf ext hw bad _ ind
    have mass := congrArg (fun f : V I=>∑ i,f i) profile
    change (∑ i,shore w _ i)=∑ i,(fiber w S c p i+fiber w S c q i) at mass
    simp only [shore,sum_ite_mem,univ_inter,sum_add_distrib] at mass
    dsimp [s];rw [sliceEq,sliceEq]
    exact mass.symm.le.trans bd
  have sizes : ∑ j,s j=value w S := by
    dsimp [s];simp_rw [sliceEq];exact fiber_total w S c rfl
  have total : value w S+h=1 := by
    have part i : shore w S i+shore w Sᶜ i=w i := by by_cases g : i∈S <;> simp [shore,g]
    have eq := sum_congr (s₁:=univ) rfl (fun i _=>part i)
    simpa only [shore,sum_add_distrib,sum_ite_mem,univ_inter,hw.2,value,h] using eq
  have bound i : 1/5-h≤s i := by
    have line := five_cycle_mass s i;rw [sizes] at line
    have p := pair (i+1) (i+3) (by omega) (by unfold linked;omega)
    have q := pair (i+2) (i+4) (by omega) (by unfold linked;omega)
    linarith
  have pairs i := pair i (i+3) (by omega) (by unfold linked;omega)
  exact ⟨fun i=>⟨bound i,by linarith only [pairs i,bound (i+3)]⟩,pairs⟩

theorem extended_window (w : V I) (hw : capacities w) (S : Finset I) (c : I→Fin 5) :
    let h := ∑ i,shore w Sᶜ i
    let s j := ∑ i,slice c (shore w S) j i
    let m := push c w
    (∀ j,1/5-h≤s j ∧ s j≤1/5+h) → (∀ j,s j+s (j+3)≤2/5) →
    (∀ j,1/5-h≤m j ∧ m j≤1/5+2*h) ∧ (∀ j,2/5-2*h≤m j+m (j+3) ∧ m j+m (j+3)≤2/5+h) := by
  let u := shore w S
  let e := shore w Sᶜ
  let d := push c e
  let h := ∑ i,e i
  let s j := ∑ i,slice c u j i
  dsimp only
  intro single pair
  have nn i : 0≤e i := by simp only [e,shore];split <;> simp [hw.1 i]
  have d0 j : 0≤d j := sum_nonneg fun i _=>by split <;> simp [nn i]
  have dt : (∑ j,d j)=h := push_mass c e
  have du j : d j≤h := (single_le_sum (s:=univ) (fun i _=>d0 i) (mem_univ j)).trans_eq dt
  have part i : w i=u i+e i := by by_cases p : i∈S <;> simp [u,e,shore,p]
  have eq j : push c w j=s j+d j := by
    dsimp [s,d,slice,push];rw [←sum_add_distrib]
    apply sum_congr rfl;intro i _;by_cases v : c i=j <;> simp [v,part i]
  have both i : d i+d (i+3)≤h := by
    have ne : i≠i+3 := by omega
    have le := sum_le_sum_of_subset_of_nonneg (s:={i,i+3}) (t:=univ) (subset_univ _) (fun j _ _=>d0 j)
    simpa [dt,ne] using le
  refine ⟨fun j=>?_,fun j=>?_⟩
  · rw [eq];constructor <;> linarith only [(single j).1,(single j).2,d0 j,du j]
  · rw [eq,eq];constructor <;> linarith only [(single j).1,(single (j+3)).1,d0 j,d0 (j+3),pair j,both j]
end
end SparseHalfSuite.Deletion
#print axioms SparseHalfSuite.Deletion.stable_pair
#print axioms SparseHalfSuite.Deletion.core_window
#print axioms SparseHalfSuite.Deletion.extended_window
