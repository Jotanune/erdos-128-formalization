import Variation
import Std.Internal.Rat
open Std.Internal
open Lean.Grind
namespace SparseHalf
variable {R : Type} [Field R] [LinearOrder R] [Ring.IsOrdered R]

theorem bipartite_floor (x b half : R) (lo : 0 ≤ x) (hi : x ≤ b) :
    (half-b)*x ≤ x*(half-x) := by
  have hh := IntModule.IsOrdered.add_le_left hi (-x)
  have h : 0 ≤ b-x := by
    calc
      (0:R) = x + -x := by grind
      _ ≤ _ := hh
      _ = _ := by grind
  have h' := IntModule.IsOrdered.add_le_right ((half-b)*x) (Ring.IsOrdered.mul_nonneg lo h)
  calc
    _ = (half-b)*x+0 := by grind
    _ ≤ _ := h'
    _ = _ := by grind

theorem k2_endpoints :
    ((1/2:Rat)-1/6)*(1/6)/2 = 1/36 ∧ (1/36:Rat)>3/125 ∧
    2*(5/6:Rat)*(1/6)=5/18 ∧ (2486/10000:Rat) ≤ 5/18 ∧ (5/18:Rat) ≤ 3197/10000 ∧
    ((1/2:Rat)-1/4)*(1/4)/2=1/32 := by decide

theorem odd_core_kernel (a b c d e : R)
    (ab : a+b=0) (bc : b+c=0) (cd : c+d=0) (de : d+e=0) (ea : e+a=0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 := by
  have h : a+a=0 := by grind
  have h2 : (2:R) ≠ 0 := by
    have H := IntModule.IsOrdered.add_lt_left (Ring.IsOrdered.zero_lt_one (R:=R)) 1
    have HH := Preorder.lt_trans (Ring.IsOrdered.zero_lt_one (R:=R))
      (show (1:R) < 1+1 from (by simpa [Semiring.zero_add] using H))
    apply Preorder.ne_of_gt
    calc
      (0:R) < _ := HH
      _ = _ := by grind
  have hi := Field.mul_inv_cancel h2
  have hz : (2:R)*a=0 := by grind
  have : a=0 := by
    calc
      a = a*((2:R)*(2:R)⁻¹) := by rw [hi]; grind
      _ = ((2:R)*a)*(2:R)⁻¹ := by grind
      _ = 0 := by rw [hz]; grind
  grind

/-- At opposite satellite sites the odd map has values ±u.
The five core sites each have half-mass 2/25. -/
theorem satellite_floor (u half : R) (hh : half+half=1)
    (z o small core : R) (hz : z=small*half*(1+u)) (ho : o=small*half*(1-u))
    (nz : 0 ≤ z) (no : 0 ≤ o) :
    5*(core*half)*(core*half) ≤ 5*(core*half)*(core*half)+z*o := by
  simpa [Semiring.add_zero] using
    IntModule.IsOrdered.add_le_right (5*(core*half)*(core*half)) (Ring.IsOrdered.mul_nonneg nz no)

theorem satellite_constants :
    (5*(2/25:Rat)*(2/25))=4/125 ∧ (4/125:Rat)>3/125 ∧
    2*(5*(4/25:Rat)*(4/25)+(1/10:Rat)*(1/10))=69/250 ∧
    (2486/10000:Rat) ≤ 69/250 ∧ (69/250:Rat) ≤ 3197/10000 ∧
    (96/1000:Rat) ≤ 1/10 ∧ (8/25:Rat) ≤ 371/1000 := by decide

def masks : List Nat := [7,11,13]
def generators : List Nat := [1,2,4,8,15]
def character (x k : Nat) : Int :=
  if ((List.range 4).filter (fun j => x.testBit j && k.testBit j)).length % 2 == 0 then 1 else -1
def level (x : Nat) := (masks.map (character x)).sum
def eigen (k : Nat) := (generators.map (fun d => character d k)).sum
def orbitSize (a b : Int) : Nat := ((List.range 16).flatMap (fun x =>
  generators.filter (fun d => let y := x ^^^ d; x < y &&
    min (level x) (level y) == a && max (level x) (level y) == b))).length

theorem clebsch_table :
    ((List.range 16).all (fun k => eigen k ≥ -3)) = true ∧
    (masks.all (fun k => eigen k == -3)) = true ∧
    ((List.range 16).all (fun k => (List.range 16).all (fun j =>
       ((List.range 16).map (fun x => character x k * character x j)).sum ==
          (if k == j then 16 else 0)))) = true ∧
    ((List.range 16).all (fun k => (List.range 16).all (fun x =>
        (generators.map (fun d => character (x ^^^ d) k)).sum == eigen k * character x k))) = true ∧
    [orbitSize (-3) 1, orbitSize (-3) 3, orbitSize (-1) (-1), orbitSize (-1) 1,
      orbitSize (-1) 3, orbitSize 1 1] = [6,4,6,12,6,6] := by decide

theorem clipped_energy (a b : R) :
    6*(1-a)*(1+b)+4*(1-a)*(1+a)+6*(1-b)*(1-b)+12*(1-b)*(1+b)+
      6*(1-b)*(1+a)+6*(1+b)*(1+b) = 40-4*(a*a+3*a*b) := by grind

theorem clipped_lower (a b : R) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (a1 : a ≤ 1) (b1 : b ≤ 1) :
    24 ≤ 40-4*(a*a+3*a*b) := by
  have h := Ring.IsOrdered.mul_le_mul_of_nonneg_left a1 a0
  have k := Ring.IsOrdered.mul_le_mul_of_nonneg_left b1 a0
  rw [Semiring.mul_one] at h k
  have X := Preorder.le_trans h a1
  have Y := Preorder.le_trans k a1
  have t := Ring.IsOrdered.mul_le_mul_of_nonneg_left Y (c:=(3:R))
    (by have z := Ring.IsOrdered.zero_le_one (R:=R)
        have u := IntModule.IsOrdered.add_le_left z (1:R)
        have v := IntModule.IsOrdered.add_le_left z ((1:R)+1)
        rw [show (3:R) = 1+(1+1) from by grind]
        exact (show (0:R) ≤ 1+(1+1) from
          Preorder.le_trans z (Preorder.le_trans (by simpa [Semiring.zero_add] using u) (by simpa [Semiring.zero_add] using v))))
  have sum := Preorder.le_trans (IntModule.IsOrdered.add_le_left X (3*(a*b)))
    (IntModule.IsOrdered.add_le_right 1 t)
  have ss := IntModule.IsOrdered.add_le_left sum (-(a*a+3*(a*b)))
  have gap : 0 ≤ 4-(a*a+3*a*b) := by
    calc
      (0:R) = a*a+3*(a*b)+ -(a*a+3*(a*b)) := by grind
      _ ≤ _ := ss
      _ = _ := by grind
  have add := IntModule.IsOrdered.add_le_left gap (4-(a*a+3*a*b))
  have dbl := IntModule.IsOrdered.add_le_left (Preorder.le_trans gap (by simpa [Semiring.zero_add] using add))
    ((4-(a*a+3*a*b))+(4-(a*a+3*a*b)))
  have all := Preorder.le_trans (Preorder.le_trans gap (by simpa [Semiring.zero_add] using add))
    (by simpa [Semiring.zero_add] using dbl)
  have last := IntModule.IsOrdered.add_le_left all (24:R)
  calc
    (24:R) = 0+24 := by grind
    _ ≤ _ := last
    _ = _ := by grind

theorem hybrid_constants : (24/1024:Rat)=3/128 ∧ (3/128:Rat)>1/50 := by decide
#print axioms clebsch_table
#print axioms clipped_lower
#print axioms bipartite_floor
#print axioms odd_core_kernel
end SparseHalf
