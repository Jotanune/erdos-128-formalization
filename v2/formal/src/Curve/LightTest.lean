import Curve.Witnesses

namespace L128.Curve
open Cover
set_option maxHeartbeats 1500000

def top {K : Type*} [Field K] (first : Bool) (k u : K) :=
  if first then 4*(23/1000)+(k-4/27)*u else 2*(23/1000)+k*u
def bot {K : Type*} [Field K] (first : Bool) (u : K) :=
  if first then 1 else 1+u
def margin {K : Type*} [Field K] (first : Bool) (k u : K) :=
  top first k u - (59/1000)*bot first u
def premium {K : Type*} [Field K] (first : Bool) (k u : K) :=
  (1+11*u/10)*top first k u - 4*(23/1000)*bot first u

def test (first : Bool) (k l h : ℚ) : Bool :=
  decide (h < l) ||
  (decide (l < h) &&
    Bernstein.check (samples (fun t => margin first k (interp l h t))) &&
    Bernstein.check (samples (fun t => premium first k (interp l h t))))

def Piece.fees (k : Piece) : Bool :=
  decide (21/250 ≤ k.coeff ∧ 4*(23/1000) ≤ k.coeff*(1+k.band.lo/7)) &&
  test true k.coeff k.band.lo (min k.band.hi (1/2)) &&
  test false k.coeff (max k.band.lo (1/2)) k.band.hi

set_option maxHeartbeats 0 in
theorem fees_ok : pieces.all Piece.fees = true := by decide +kernel

noncomputable section
variable {f : ℝ → ℝ} {k l h : ℚ} {u : ℝ} {first : Bool}

def lightFee (u : ℝ) := max (59/1000) (4*(23/1000)/(1+11*u/10))
def heavyFee (u : ℝ) := max (21/250) (4*(23/1000)/(1+u/7))

theorem Lin.top (hf : Lin f) (s : Bool) (k : ℝ) : Lin (fun t => Curve.top s k (f t)) := by
  cases s <;> simp only [Curve.top,Bool.false_eq_true,if_false,if_true] <;>
    exact (Lin.const _).add (hf.scale _)
theorem Lin.bot (hf : Lin f) (s : Bool) : Lin (fun t => Curve.bot s (f t)) := by
  cases s
  · exact (Lin.const _).add hf
  · exact Lin.const 1
theorem Lin.margin (hf : Lin f) (s : Bool) (k : ℝ) : Cubic (fun t => Curve.margin s k (f t)) :=
  ((hf.top s k).sub ((hf.bot s).scale _)).quad.cubic
theorem Lin.premium (hf : Lin f) (s : Bool) (k : ℝ) : Cubic (fun t => Curve.premium s k (f t)) :=
  ((((Lin.const _).add ((hf.scale _).div _)).mul (hf.top s k)).sub
    ((hf.bot s).scale _).quad).cubic

theorem test_sound (hh : test first k l h = true)
    (hu : 0 ≤ u) (hl : (l:ℝ) ≤ u) (hu' : u ≤ h) :
    lightFee u * bot first u ≤ top first (k:ℝ) u := by
  simp only [test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hh
  rcases hh with hr|⟨⟨hp,hf⟩,hg⟩
  · exact False.elim ((show (h:ℝ) < l by exact_mod_cast hr).not_ge (hl.trans hu'))
  obtain ⟨t,ht,ht',he⟩ := path (by exact_mod_cast hp) hl hu'
  have hf' := ((linear_path l h).margin first k).bernstein
    (F:=fun b => margin first k (interp l h b))
    (by intro;cases first <;> simp [margin,top,bot,interp]) hf ht ht'
  have hg' := ((linear_path l h).premium first k).bernstein
    (F:=fun b => premium first k (interp l h b))
    (by intro;cases first <;> simp [premium,top,bot,interp]) hg ht ht'
  rw [he,margin] at hf'
  rw [he,premium] at hg'
  unfold lightFee
  rcases max_choice (59/1000:ℝ) (4*(23/1000)/(1+11*u/10)) with hm|hm
  · rw [hm];exact sub_nonneg.mp hf'
  rw [hm,div_mul_eq_mul_div]
  exact (div_le_iff₀' (by positivity : 0 < 1+11*u/10)).mpr (sub_nonneg.mp hg')

theorem Piece.fees_sound {p : Piece} (hp : p ∈ pieces) (hu : 0 ≤ u) (h : Holds p.band u) :
    heavyFee u ≤ p.coeff ∧
    (u ≤ 1/2 → lightFee u ≤ 4*(23/1000)+((p.coeff:ℝ)-4/27)*u) ∧
    (1/2 ≤ u → lightFee u*(1+u) ≤ 2*(23/1000)+(p.coeff:ℝ)*u) := by
  have hh := List.all_eq_true.mp fees_ok p hp
  simp only [Piece.fees,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := hh
  have ha' : ((21/250:ℚ):ℝ) ≤ p.coeff := by exact_mod_cast ha
  have hb' : ((4*(23/1000):ℚ):ℝ) ≤ ((p.coeff*(1+p.band.lo/7):ℚ):ℝ) := by exact_mod_cast hb
  push_cast at ha' hb'
  refine ⟨max_le ha' ?_,?_,?_⟩
  · apply (div_le_iff₀ (by positivity : (0:ℝ) < 1+u/7)).mpr
    exact hb'.trans (mul_le_mul_of_nonneg_left (by linarith only [h.1]) (by linarith only [ha']))
  · intro hm
    have H := test_sound hc hu h.1 (by push_cast;exact le_min h.2 hm)
    simpa [top,bot] using H
  · intro hm
    have H := test_sound hd hu (by push_cast;exact max_le h.1 hm) h.2
    exact H
end
end L128.Curve
#print axioms L128.Curve.Piece.fees_sound

