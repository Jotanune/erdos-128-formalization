import Rigidity_KernelCountableBlocks

open MeasureTheory Set Filter
namespace SparseHalfSuite.Graphon
noncomputable section
variable {J : Type} [DecidableEq J]

/-- The two exceptional labels are the core and the independent remainder. -/
abbrev ShoreLabel (J : Type) := (Bool ⊕ J) ⊕ J
def coreLabel : ShoreLabel J := .inl (.inl false)
def restLabel : ShoreLabel J := .inl (.inl true)
def smallLabel (i : J) : ShoreLabel J := .inl (.inr i)
def largeLabel (i : J) : ShoreLabel J := .inr i

def sideValues (a r : ℝ) (u v : J → ℝ) : ShoreLabel J → ℝ :=
  Sum.elim (Sum.elim (fun b => if b then r else a) u) v

def matchingBill (s t : ShoreLabel J) : ℝ :=
  match s,t with
  | .inl (.inl false), _ => 1
  | _, .inl (.inl false) => 1
  | .inl (.inr i), .inr j | .inr j, .inl (.inr i) => if i=j then 1 else 0
  | _,_ => 0

omit [DecidableEq J] in theorem shore_sum (a r : ℝ) {u v : J → ℝ} (su : Summable u) (sv : Summable v) :
    HasSum (sideValues a r u v) (a+r+(∑' i,u i)+(∑' i,v i)) := by
  have two : HasSum (fun b : Bool => if b then r else a) (a+r) := by
    simpa [add_comm] using hasSum_fintype (fun b : Bool => if b then r else a)
  have inner : HasSum (Sum.elim (fun b : Bool => if b then r else a) u) (a+r+∑' i,u i) :=
    HasSum.sum (f := Sum.elim (fun b : Bool => if b then r else a) u) two su.hasSum
  exact HasSum.sum (f := sideValues a r u v) inner sv.hasSum

theorem matching_range (s t : ShoreLabel J) : matchingBill s t ∈ Icc 0 1 := by
  rcases s with (a|i)|i <;> rcases t with (b|j)|j
  all_goals try cases a
  all_goals try cases b
  all_goals simp [matchingBill,Set.mem_Icc] <;> split_ifs <;> norm_num

theorem matching_rows {r : ℝ} (u v : J → ℝ) (s : ShoreLabel J) :
    let w := sideValues 0 r u v
    (∑' (t : ShoreLabel J), matchingBill s t * (w s*w t)) =
      sideValues 0 0 (fun i => u i*v i) (fun i => u i*v i) s := by
  classical
  dsimp only
  rcases s with (a|i)|i
  · cases a
    · simp [sideValues]
    · have off (t : ShoreLabel J) : matchingBill (restLabel (J := J)) t *
          (sideValues 0 r u v restLabel*sideValues 0 r u v t) = 0 := by
        rcases t with (b|j)|j
        · cases b <;> simp [restLabel,matchingBill,sideValues]
        all_goals simp [restLabel,matchingBill,sideValues]
      exact (tsum_congr off).trans (by simp [sideValues])
  · rw [tsum_eq_single (largeLabel i)]
    · simp [smallLabel,largeLabel,matchingBill,sideValues]
    · intro t ne
      rcases t with (b|j)|j
      · cases b <;> simp [matchingBill,sideValues]
      · simp [matchingBill]
      · have diff : i ≠ j := fun e => ne (by subst j; rfl)
        simp [matchingBill,diff]
  · rw [tsum_eq_single (smallLabel i)]
    · simp [smallLabel,largeLabel,matchingBill,sideValues,mul_comm]
    · intro t ne
      rcases t with (b|j)|j
      · cases b <;> simp [matchingBill,sideValues]
      · have diff : j ≠ i := fun e => ne (by subst j; rfl)
        simp [matchingBill,diff]
      · simp [matchingBill]

end
end SparseHalfSuite.Graphon
#print axioms SparseHalfSuite.Graphon.shore_sum
#print axioms SparseHalfSuite.Graphon.matching_range
#print axioms SparseHalfSuite.Graphon.matching_rows

