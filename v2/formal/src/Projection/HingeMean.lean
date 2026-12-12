import Projection.Hinge

namespace L128.Bound23.Price.Projection
open Erdos128
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


open Universal Universal.Fill Curve Curve.Reserve
namespace Hinge

variable [Fintype V] {U : ℝ} {p : V→ℝ}

def usePart (w p : V→ℝ) (U : ℝ) (i : V) := w i * p i / U

theorem feasible (hw : Normalized w) (hu : 0<U) (h : ∀ i,0 ≤ p i ∧ p i ≤ U) :
    Subweight w (usePart w p U) := by
  intro i
  exact ⟨div_nonneg (mul_nonneg (hw.1 i) (h i).1) hu.le,
    (div_le_iff₀ hu).mpr (mul_le_mul_of_nonneg_left (h i).2 (hw.1 i))⟩

theorem total (hw : Normalized w) (p : V→ℝ) (hu : 0<U) :
    lawMean w (fun i=>2*p i-U)=U*(2*(∑ i,usePart w p U i)-1) := by
  rw [lawMean_sub,lawMean_smul,lawMean_const hw]
  unfold lawMean usePart
  rw [←Finset.sum_div]
  field_simp

theorem retained (G : SimpleGraph V) (w p : V→ℝ) (hu : 0<U) (v : V) :
    lawMean w (fun i=>if G.Adj v i then p i else 0) =
      U*weightedDegree G (usePart w p U) v := by
  unfold lawMean weightedDegree usePart
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h:G.Adj v i
  · simp only [h,↓reduceIte]
    field_simp
  · simp [h]

theorem achieved (G : SimpleGraph V) (w p : V→ℝ) (hu : 0<U) :
    lawMean w (fun i=>lawMean w (fun j=>if G.Adj i j then p i*p j else 0)) =
      U^2*density G (usePart w p U) := by
  unfold lawMean density energy usePart
  rw [show ∀ x:ℝ,2*(x/2)=x by intro x;ring,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h:G.Adj i j
  · simp only [h,↓reduceIte]
    field_simp
    ring
  · simp [h]

theorem mean_tangent (hw : Normalized w) (η r U : ℝ) (a : V→ℝ) :
    lawMean w (fun i=>tangent η r U (a i))=tangent η r U (lawMean w a) := by
  simp only [tangent,lawMean_add,lawMean_smul,lawMean_sub,lawMean_const hw]

def entry (z k B c : ℝ) (e : Bool) (U p X L J v q Y M K : ℝ) :=
  4*z*((if e then p*q else 0)-B*U*v-(L*Y+M*X)/2-k*X*Y)+
    (z*X+(L-J+(k-c)*X))*(z*Y+(M-K+(k-c)*Y))

theorem average_entry (hw : Normalized w) (p X L : V→ℝ) (hu : 0<U) (z k J : ℝ) :
    lawMean w (fun i=>lawMean w (fun j=>
      entry z k (2*(23/1000)) (59/1000) (decide (G.Adj i j))
        U (p i) (X i) (L i) J U (p j) (X j) (L j) J)) =
    potential z k (U^2*(density G (usePart w p U)-2*(23/1000)))
      (lawMean w L) J (lawMean w X) := by
  unfold entry
  simp only [decide_eq_true_eq,lawMean_add,lawMean_sub,lawMean_smul,mean_div,
    mean_right,lawMean_const hw,achieved G w p hu]
  unfold potential link
  ring

theorem paid_entry (bcl : Selection.Partitions.{u}) (s : Scope G w) (v : V)
    {z η r J : ℝ} (he : 0≤η) (he' : η≤1) (hz : 0<z) (hu : 0<U)
    (hp : ∀ i,0≤p i ∧ p i≤U)
    (hJ : U*(density G w-4*(23/1000))≤J) :
    let X:=fun i=>2*p i-U
    let L:=fun i=>tangent η r U (if G.Adj v i then p i else 0)
    0 ≤ lawMean w (fun i=>lawMean w (fun j=>
      entry z (slope η) (2*(23/1000)) (59/1000) (decide (G.Adj i j))
        U (p i) (X i) (L i) J U (p j) (X j) (L j) J)) := by
  dsimp only
  rw [average_entry s.hw _ _ _ hu]
  exact physical bcl s (feasible s.hw hu hp)
    (d:=2*(∑ i,usePart w p U i)-1) (by ring) v he he' hz hu (total s.hw p hu) hJ
    (by rw [mean_tangent s.hw,retained G w p hu])
end Hinge

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Hinge.feasible
#print axioms L128.Bound23.Price.Projection.Hinge.total
#print axioms L128.Bound23.Price.Projection.Hinge.retained
#print axioms L128.Bound23.Price.Projection.Hinge.achieved
#print axioms L128.Bound23.Price.Projection.Hinge.mean_tangent
#print axioms L128.Bound23.Price.Projection.Hinge.average_entry
#print axioms L128.Bound23.Price.Projection.Hinge.paid_entry
