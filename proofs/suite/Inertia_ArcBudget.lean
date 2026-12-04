import Inertia_CycleArc
import Inertia_InterfaceMass
open Finset R3Spectral
namespace SparseHalfSuite.PentagonGluing
open Cuts
noncomputable section

def corner {I J : Type} [DecidableEq I] [DecidableEq J] (i i' : I) (j j' : J) (a : I) (b : J) : Bool :=
  decide ((a=i ∧ b=j) ∨ (a=i' ∧ b=j'))

theorem two_links {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (p : V I) (q : V J) (p0 : ∀ i,0≤p i) (q0 : ∀ j,0≤q j) (i i' : I) (j j' : J) :
    (∑ a,∑ b,p a*q b*bit (corner i i' j j' a b))≤p i*q j+p i'*q j' := by
  let atom (c : I) (d : J) (a : I) (b : J) := if a=c ∧ b=d then p a*q b else 0
  have one a b : p a*q b*bit (corner i i' j j' a b)≤atom i j a b+atom i' j' a b := by
    by_cases h : a=i ∧ b=j <;> by_cases s : a=i' ∧ b=j'
    all_goals simp [corner,bit,atom,h,s] <;> exact ite_nonneg (mul_nonneg (p0 _) (q0 _)) le_rfl
  have total c d : (∑ a,∑ b,atom c d a b)=p c*q d := by
    have row a : (∑ b,atom c d a b)=(if a=c then p a*q d else 0) := by
      by_cases h : a=c <;> simp [atom,h]
    simp_rw [row];simp
  have le := sum_le_sum (s:=univ) (fun a _=>sum_le_sum (s:=univ) (fun b _=>one a b))
  simp only [sum_add_distrib,total] at le;exact le

variable {n k : ℕ} [NeZero (n+k)]
def firstOf {t : ℕ} (h : 0<t) : Fin t := ⟨0,h⟩
def lastOf {t : ℕ} (h : 0<t) : Fin t := ⟨t-1,by omega⟩

theorem crossing_corner (np : 0<n) (kp : 0<k) (r : Fin (n+k)) (i : Fin n) (j : Fin k)
    (adj : cyclicAdj (leftSite r i) (rightSite r j)) :
    corner (lastOf np) (firstOf np) (firstOf kp) (lastOf kp) i j=true := by
  unfold corner;apply decide_eq_true
  rcases arc_boundary np kp r i j adj with h|h
  · left;constructor <;> apply Fin.ext <;> dsimp [firstOf,lastOf] <;> omega
  · right;constructor <;> apply Fin.ext <;> dsimp [firstOf,lastOf] <;> omega

theorem normalized_links {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (p : V I) (q : V J) (p0 : ∀ i,0≤p i) (q0 : ∀ j,0≤q j)
    (i i' : I) (j j' : J) {a b : ℝ} (ap : 0<a) (bp : 0<b)
    (budget : p i*q j+p i'*q j'≤2/5*(a*b)) :
    (∑ s,∑ t,(p s/a)*(q t/b)*bit (corner i i' j j' s t))≤2/5 := by
  have le := two_links (fun s=>p s/a) (fun t=>q t/b) (fun s=>div_nonneg (p0 _) ap.le) (fun t=>div_nonneg (q0 _) bp.le) i i' j j'
  refine le.trans ?_
  have eq : p i/a*(q j/b)+p i'/a*(q j'/b)=(p i*q j+p i'*q j')/(a*b) := by ring
  rw [eq];exact (div_le_iff₀ (mul_pos ap bp)).mpr budget
end
end SparseHalfSuite.PentagonGluing
#print axioms SparseHalfSuite.PentagonGluing.two_links
#print axioms SparseHalfSuite.PentagonGluing.crossing_corner
#print axioms SparseHalfSuite.PentagonGluing.normalized_links

