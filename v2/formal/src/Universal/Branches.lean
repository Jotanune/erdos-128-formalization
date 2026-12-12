import Universal.SignedPrice
import Universal.Retention

/-! S138, (9). Unmarked and marked heavy branches and the strengthened
light branch. The two branches refer to a single physical subweight. -/
namespace L128.Universal.Price
open Erdos128
noncomputable section
set_option maxHeartbeats 600000
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w P H A : V → ℝ}
variable {b d y a L C r e : ℝ}

structure Branches (b r L C d e : ℝ) : Prop where
  heavy : 0 ≤ d → 2*b + L*d ≤ e
  light : d ≤ 0 → 2*b + (r-4*b)*d + C*d^2 ≤ e

theorem heavy_quad (tf : TriangleFree G) (ce : NoCheapHalf G w b)
    (hb : 23/1000 ≤ b) (hp : Subweight w P) (hm : ∑ v, P v = (1+d)/2)
    (hd : 0 ≤ d) (hu : d ≤ 1) :
    2*b + (4*b+7*b*d/3)*d ≤ 2*energy G P := by
  have hn : 0 ≤ b := by linarith
  rcases le_total d (1/5) with h|h
  · apply le_of_mul_le_mul_left _ (show 0 < 1-d by linarith)
    linarith only [deletion_short tf ce hb hp hm hd h,
      mul_nonneg hn (sq_nonneg d), mul_nonneg hn (pow_nonneg hd 3)]
  · have hx : 0 ≤ b*(1-d)*(1+3*d) := by
      have hh := sub_nonneg.mpr hu
      positivity
    linarith only [deletion_long tf ce hb hp hm h,hx]

theorem Split.light_quad (h : Split w P H y) (tf : TriangleFree G)
    (ce : NoCheapHalf G w b) (hb : 23/1000 ≤ b) (hy : 0 ≤ y) (hu : y ≤ 1) :
    2*b + (4*b-density G w)*y + (13*b/6)*y^2 ≤ 2*energy G P := by
  have hn : 0 ≤ b := by linarith
  rcases le_total y (1/5) with hl | hl
  · have hh : 2*b+4*b*y ≤ 2*energy G H := by
      apply le_of_mul_le_mul_left _ (show 0 < 1-y by linarith)
      linarith only [deletion_short tf ce hb h.rest h.other hy hl,mul_nonneg hn (sq_nonneg y)]
    have hk : 13*b/6+3/16*y ≤ 4*b := by linarith only [hb,hl]
    linarith only [h.light_fill tf ce hy,mul_le_mul_of_nonneg_left hh hy,
      mul_le_mul_of_nonneg_right hk (sq_nonneg y)]
  · have ht : 0 < 1+y := by linarith
    have he : y/(1+y)*(25/12*b*(1+y)^2) = 25/12*b*y*(1+y) := by field_simp; ring
    linarith only [h.light_proportional ce hy,he,
      mul_le_mul_of_nonneg_left (deletion_long tf ce hb h.rest h.other hl) (div_nonneg hy ht.le),
      mul_nonneg (mul_nonneg hn hy) (sub_nonneg.mpr hu)]

theorem of_heavy (tf : TriangleFree G) (hw : Normalized w)
    (ce : NoCheapHalf G w b) (hb : 23/1000 ≤ b)
    (hp : Subweight w P) (hm : ∑ v, P v = (1+d)/2)
    (hc : C ≤ 13*b/6) (heavy : 0 ≤ d → 2*b+L*d ≤ 2*energy G P) :
    Branches b (density G w) L C d (2*energy G P) := by
  refine ⟨heavy,?_⟩
  intro hd
  have h := complement hw hp (y:=-d) (by linarith only [hm])
  have hu : -d ≤ 1 := by
    linarith only [hm,Finset.sum_nonneg (s:=Finset.univ) fun v _ => (hp v).1]
  linarith only [h.light_quad tf ce hb (neg_nonneg.mpr hd) hu,
    mul_le_mul_of_nonneg_right hc (sq_nonneg d)]

theorem unmarked (tf : TriangleFree G) (hw : Normalized w)
    (ce : NoCheapHalf G w b) (hb : 23/1000 ≤ b)
    (hp : Subweight w P) (hm : ∑ v, P v = (1+d)/2)
    (hc : C ≤ 13*b/6) {B : ℝ} (hB : B ≤ 7*b/3) :
    Branches b (density G w) (4*b+B*d) C d (2*energy G P) := by
  apply of_heavy tf hw ce hb hp hm hc
  intro hd
  have hu : d ≤ 1 := by
    linarith only [hm,hw.2,Finset.sum_le_sum (s:=Finset.univ) fun v _ => (hp v).2]
  linarith only [heavy_quad tf ce hb hp hm hd hu,mul_le_mul_of_nonneg_right hB (sq_nonneg d)]

def mark (b a q : ℝ) := 2*b*(2*q-(1-2*a)*q^2)

theorem mark_le (hb : 0 < b) (ha : a < 1/2) (q : ℝ) :
    mark b a q ≤ 2*b/(1-2*a) := by
  rw [mark,le_div_iff₀ (show 0 < 1-2*a by linarith)]
  linarith only [mul_nonneg hb.le (sq_nonneg (1-(1-2*a)*q))]

theorem marked (tf : TriangleFree G) (hw : Normalized w)
    (ce : NoCheapHalf G w b) (hb : 23/1000 ≤ b)
    (hp : Subweight w P) (hm : ∑ v, P v = (1+d)/2)
    (hc : C ≤ 13*b/6) (ha : Subweight P A) (hz : energy G A = 0)
    (hm' : ∑ v, A v = a) (q : ℝ) :
    Branches b (density G w) (mark b a q) C d (2*energy G P) := by
  have hb' : 0 < b := by linarith
  apply of_heavy tf hw ce hb hp hm hc
  intro hd
  have hl := mark_le hb' (independent_mass ce hb' hp ha hz hm') q
  exact (add_le_add_left (mul_le_mul_of_nonneg_right hl hd) _).trans
    (retain ce hb' hp ha hz hm' hm hd)

theorem root_marked (tf : TriangleFree G) (hw : Normalized w)
    (ce : NoCheapHalf G w b) (hb : 23/1000 ≤ b)
    (hp : Subweight w P) (hm : ∑ v, P v = (1+d)/2)
    (hc : C ≤ 13*b/6) (v : V) (q : ℝ) :
    Branches b (density G w) (mark b (weightedDegree G P v) q) C d (2*energy G P) := by
  have ha : Subweight P (restricted P (neighborSites G v)) := by
    intro u
    by_cases h : G.Adj v u <;> simp [restricted,neighborSites,h,(hp u).1]
  exact marked tf hw ce hb hp hm hc ha
    (energy_restricted_independent G P _ (neighborhood_independent G tf v)) rfl q

end
end L128.Universal.Price
#print axioms L128.Universal.Price.unmarked
#print axioms L128.Universal.Price.root_marked
