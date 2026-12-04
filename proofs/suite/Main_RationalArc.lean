import Main_Core
namespace SparseHalfSuite.Cycle
noncomputable section
abbrev Plane := ℝ×ℝ
def inner2 (u v : Plane) := u.1*v.1+u.2*v.2
def reflect (u : Plane) : Plane := (-u.1,u.2)
def signPoint (s : ℝ) (u : Plane) : Plane := (s*u.1,s*u.2)
def arc (k j : ℕ) : Plane :=
  let a := (k:ℝ)
  let b := (j:ℝ)
  ((a^2-b^2)/(a^2+b^2),2*a*b/(a^2+b^2))

theorem arc_unit {k : ℕ} (hk : 0<k) (j : ℕ) : inner2 (arc k j) (arc k j)=1 := by
  have pos : 0<(k:ℝ) := by exact_mod_cast hk
  unfold arc inner2
  dsimp only
  field_simp [show (k:ℝ)^2+(j:ℝ)^2≠0 by positivity];ring

theorem arc_start {k : ℕ} (hk : 0<k) : arc k 0=(1,0) := by
  have pos : 0<(k:ℝ) := by exact_mod_cast hk
  simp [arc,pos.ne']

theorem arc_mid {k : ℕ} (hk : 0<k) : arc k k=(0,1) := by
  have pos : 0<(k:ℝ) := by exact_mod_cast hk
  unfold arc;dsimp only;congr 1
  · simp
  · field_simp;ring

theorem gap {k : ℕ} (hk : 0<k) (j : ℕ) :
    1-inner2 (arc k j) (arc k (j+1))≤2/(k:ℝ)^2 := by
  have pos : 0<(k:ℝ) := by exact_mod_cast hk
  let d : ℝ := (k:ℝ)^2+(j:ℝ)^2
  let e : ℝ := (k:ℝ)^2+((j:ℝ)+1)^2
  have d0 : 0<d := by dsimp [d];positivity
  have e0 : 0<e := by dsimp [e];positivity
  have exactGap : 1-inner2 (arc k j) (arc k (j+1))=2*(k:ℝ)^2/(d*e) := by
    unfold inner2 arc
    dsimp [d,e] at *
    push_cast
    field_simp [d0.ne',e0.ne'];ring
  have lower : (k:ℝ)^2*(k:ℝ)^2≤d*e := mul_le_mul
    (by dsimp [d];linarith only [sq_nonneg (j:ℝ)])
    (by dsimp [e];linarith only [sq_nonneg ((j:ℝ)+1)]) (sq_nonneg _) d0.le
  rw [exactGap]
  apply (div_le_div_iff₀ (mul_pos d0 e0) (by positivity)).mpr
  linarith only [lower]

def semi (k i : ℕ) : Plane := if i≤k then arc k i else reflect (arc k (2*k-i))
def oriented (k i : ℕ) : Plane := signPoint ((-1:ℝ)^i) (semi k i)

theorem right_arc {k i : ℕ} (hk : 0 < k) (right : k ≤ i) : semi k i=reflect (arc k (2*k-i)) := by
  by_cases eq : i=k
  · subst i;simp [semi,show 2*k-k=k by omega,arc_mid hk,reflect]
  · simp [semi,show ¬i≤k by omega]

theorem semi_unit {k : ℕ} (hk : 0<k) (i : ℕ) : inner2 (oriented k i) (oriented k i)=1 := by
  have unit : inner2 (semi k i) (semi k i)=1 := by
    by_cases h : i≤k
    · simp [semi,h,arc_unit hk]
    · simpa [semi,h,inner2,reflect] using arc_unit hk (2*k-i)
  have scalar : ((-1:ℝ)^i)^2=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  have eq (s : ℝ) (u : Plane) : inner2 (signPoint s u) (signPoint s u)=s^2*inner2 u u := by
    unfold inner2 signPoint;ring
  rw [oriented,eq,scalar,unit,mul_one]

theorem signed_gap {k i : ℕ} (hk : 0<k) (end' : i<2*k) :
    1+inner2 (oriented k i) (oriented k (i+1))≤2/(k:ℝ)^2 := by
  have cancel (u v : Plane) : inner2 (signPoint ((-1:ℝ)^i) u) (signPoint ((-1:ℝ)^(i+1)) v)=
      -inner2 u v := by
    have scalar : ((-1:ℝ)^i)^2=1 := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
    have fact (s : ℝ) : inner2 (signPoint s u) (signPoint (s*(-1)) v)= -s^2*inner2 u v := by
      unfold inner2 signPoint;ring
    rw [pow_succ,fact,scalar];ring
  simp only [oriented,cancel,←sub_eq_add_neg]
  by_cases left : i<k
  · simpa [semi,left.le,show i+1≤k by omega] using gap hk i
  · let j := 2*k-(i+1)
    have one : 2*k-i=j+1 := by dsimp [j];omega
    rw [right_arc (i:=i) hk (by omega),right_arc (i:=i+1) hk (by omega),one]
    have rev (a b : Plane) : inner2 (reflect a) (reflect b)=inner2 b a := by
      unfold inner2 reflect;ring
    rw [rev]
    exact gap hk j

theorem closing {k : ℕ} (hk : 0<k) : 1+inner2 (oriented k (2*k)) (oriented k 0)=0 := by
  have even : (-1:ℝ)^(2*k)=1 := by rw [pow_mul];norm_num
  simp [oriented,right_arc hk (show k≤2*k by omega),semi,arc_start hk,show ¬2*k≤k by omega,
    even,signPoint,inner2,reflect]
end
end SparseHalfSuite.Cycle
#print axioms SparseHalfSuite.Cycle.arc_unit
#print axioms SparseHalfSuite.Cycle.arc_start
#print axioms SparseHalfSuite.Cycle.arc_mid
#print axioms SparseHalfSuite.Cycle.gap
#print axioms SparseHalfSuite.Cycle.right_arc
#print axioms SparseHalfSuite.Cycle.semi_unit
#print axioms SparseHalfSuite.Cycle.signed_gap
#print axioms SparseHalfSuite.Cycle.closing
