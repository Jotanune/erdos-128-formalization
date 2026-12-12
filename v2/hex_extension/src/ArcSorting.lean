import ArcPeriod
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Arc
open Minimum PathStructure DegreeReduction Vega Cuts Regular
noncomputable section
set_option maxHeartbeats 1500000
variable {n k : ℕ}

variable {I : Type} [Fintype I]

theorem sorted (φ : I→Fin (3*k-1)) {n : ℕ} (size : Fintype.card I=n) :
    ∃ e : Fin n ≃ I, Monotone (φ ∘ e):=by
  let id:=Fintype.equivFin I
  let g (i:I):=toLex (φ i,id i)
  have ig : Function.Injective g:=by
    intro i j eq
    exact id.injective (congrArg (fun q=>(ofLex q).2) eq)
  letI : LinearOrder I:=LinearOrder.lift' g ig
  let e:=Fintype.orderIsoFinOfCardEq I size
  refine ⟨e.toEquiv,?_⟩
  intro i j ij
  have cmp : g (e i)≤g (e j):=e.monotone ij
  exact (Prod.Lex.toLex_le_toLex.mp cmp).elim LT.lt.le (fun eq=>eq.1.le)

structure Sequence (I:Type) (n k : ℕ) where
  size : 0<n
  positive : 0<k
  site : Fin n ≃ I
  label : I→Fin (3*k-1)
  increasing : Monotone (label ∘ site)

namespace Sequence
variable (s : Sequence I n k)

def index (i : ℕ) : Fin n:=⟨i%n,Nat.mod_lt _ s.size⟩
def point (i : ℕ) : I:=s.site (s.index i)
def base (i : ℕ):= (s.label (s.point i)).val
def level (i : ℕ):=s.base i+(3*k-1)*(i/n)

omit [Fintype I] in
theorem level_mono : Monotone s.level:=by
  intro i j ij
  unfold level
  rcases (show i/n≤j/n from Nat.div_le_div_right ij).eq_or_lt with same|off
  · have m : s.index i≤s.index j:=by
      change i%n≤j%n
      have e:=Nat.div_add_mod i n
      rw [same] at e
      have f:=Nat.div_add_mod j n
      omega
    rw [same]
    exact Nat.add_le_add_right ((s.increasing m):s.base i≤s.base j) _
  · have g:=Nat.mul_le_mul_left (3*k-1) (show i/n+1≤j/n from off)
    rw [Nat.mul_succ] at g
    have r : s.base i<3*k-1:=(s.label _).isLt
    omega

omit [Fintype I] in
theorem point_shift (i : ℕ) : s.point (i+n)=s.point i:=by
  simp [point,index,Nat.add_mod_right]

omit [Fintype I] in
theorem level_lap (i : ℕ) : s.level (i+n)=s.level i+(3*k-1):=by
  rw [level,level,base,s.point_shift,←base,Nat.add_div_right i s.size,Nat.mul_succ]
  omega

def layout : Circle n k := ⟨s.size,s.positive,s.level,s.level_mono,s.level_lap⟩

omit [Fintype I] in
theorem hit {i j : ℕ} (lo : i≤j) (hi : j< i+n) :
    Crown.cyclic k (s.base i) (s.base j)=true ↔
      s.layout.f i+k≤s.layout.f j ∧ s.layout.f j<s.layout.f i+2*k :=by
  have k0:=s.positive
  have u : s.base i<3*k-1:=(s.label _).isLt
  have v : s.base j<3*k-1:=(s.label _).isLt
  have h:=s.level_mono lo
  have r:=s.level_mono hi.le
  rw [s.level_lap] at r
  have a : i/n≤j/n:=Nat.div_le_div_right lo
  have b : j/n≤ i/n+1:=by
    rw [←Nat.add_div_right i s.size]
    exact Nat.div_le_div_right hi.le
  change _ ↔ s.level i+k≤s.level j ∧ s.level j<s.level i+2*k
  unfold level at h r ⊢
  simp only [Crown.cyclic,decide_eq_true_eq]
  rcases show j/n=i/n ∨ j/n=i/n+1 by omega with e|e
  · rw [e] at h r ⊢
    omega
  · rw [e,Nat.mul_succ] at h r ⊢
    omega

omit [Fintype I] in
theorem point_repeats {i j : ℕ} (lo : i≤j) (hi : j< i+n) (eq : s.point i=s.point j) : i=j:=by
  have e : i%n=j%n:=congrArg Fin.val (s.site.injective eq)
  have b : j/n≤ i/n+1:=by
    rw [←Nat.add_div_right i s.size]
    exact Nat.div_le_div_right hi.le
  have a : i/n≤j/n:=Nat.div_le_div_right lo
  have u:=Nat.div_add_mod i n
  have v:=Nat.div_add_mod j n
  rw [e] at u
  rcases show j/n=i/n ∨ j/n=i/n+1 by omega with d|d
  · rw [d] at v
    omega
  · rw [d,Nat.mul_succ] at v
    omega
end Sequence

end
end SparseHalfSuite.Graphon.Third.Arc
#print axioms SparseHalfSuite.Graphon.Third.Arc.sorted
#print axioms SparseHalfSuite.Graphon.Third.Arc.Sequence.level_mono
#print axioms SparseHalfSuite.Graphon.Third.Arc.Sequence.point_shift
#print axioms SparseHalfSuite.Graphon.Third.Arc.Sequence.level_lap
#print axioms SparseHalfSuite.Graphon.Third.Arc.Sequence.hit
#print axioms SparseHalfSuite.Graphon.Third.Arc.Sequence.point_repeats
