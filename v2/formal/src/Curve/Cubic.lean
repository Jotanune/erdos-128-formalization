import Verify.Bernstein

/- Three interpolation levels are sufficient for all seven quadratic
improvements. The coefficients passed to the existing Bernstein checker
include their binomial factors. -/
namespace L128.Curve
noncomputable section
set_option maxHeartbeats 1500000

def Lin (f : ℝ → ℝ) := ∃ a b : ℝ, ∀ t, f t = a+b*t
def Quad (f : ℝ → ℝ) := ∃ a b c : ℝ, ∀ t, f t = a+b*t+c*t^2
def Cubic (f : ℝ → ℝ) := ∃ a b c d : ℝ, ∀ t, f t = a+b*t+c*t^2+d*t^3
variable {f g : ℝ → ℝ}

theorem Lin.const (x : ℝ) : Lin (fun _ => x) := ⟨x,0,by intro;ring⟩
theorem Lin.add (hf : Lin f) (hg : Lin g) : Lin (fun t => f t + g t) := by
  obtain ⟨a,b,ha⟩ := hf
  obtain ⟨c,d,hc⟩ := hg
  exact ⟨a+c,b+d,by intro t;simp only [ha,hc];ring⟩
theorem Lin.sub (hf : Lin f) (hg : Lin g) : Lin (fun t => f t - g t) := by
  obtain ⟨a,b,ha⟩ := hf
  obtain ⟨c,d,hc⟩ := hg
  exact ⟨a-c,b-d,by intro t;simp only [ha,hc];ring⟩
theorem Lin.scale (x : ℝ) (hf : Lin f) : Lin (fun t => x*f t) := by
  obtain ⟨a,b,ha⟩ := hf
  exact ⟨x*a,x*b,by intro t;simp only [ha];ring⟩
theorem Lin.div (hf : Lin f) (x : ℝ) : Lin (fun t => f t/x) := by
  obtain ⟨a,b,ha⟩ := hf
  exact ⟨a/x,b/x,by intro t;simp only [ha];ring⟩
theorem Lin.quad (hf : Lin f) : Quad f := by
  obtain ⟨a,b,ha⟩ := hf
  exact ⟨a,b,0,by intro t;simp only [ha];ring⟩
theorem Lin.mul (hf : Lin f) (hg : Lin g) : Quad (fun t => f t*g t) := by
  obtain ⟨a,b,ha⟩ := hf
  obtain ⟨c,d,hc⟩ := hg
  exact ⟨a*c,a*d+b*c,b*d,by intro t; simp only [ha,hc]; ring⟩
theorem Lin.sq (hf : Lin f) : Quad (fun t => (f t)^2) := by
  simpa only [pow_two] using hf.mul hf
theorem Quad.add (hf : Quad f) (hg : Quad g) : Quad (fun t => f t+g t) := by
  obtain ⟨a,b,c,ha⟩ := hf
  obtain ⟨d,e,h,hd⟩ := hg
  exact ⟨a+d,b+e,c+h,by intro t;simp only [ha,hd];ring⟩
theorem Quad.sub (hf : Quad f) (hg : Quad g) : Quad (fun t => f t-g t) := by
  obtain ⟨a,b,c,ha⟩ := hf
  obtain ⟨d,e,h,hd⟩ := hg
  exact ⟨a-d,b-e,c-h,by intro t;simp only [ha,hd];ring⟩
theorem Quad.scale (x : ℝ) (hf : Quad f) : Quad (fun t => x*f t) := by
  obtain ⟨a,b,c,ha⟩ := hf
  exact ⟨x*a,x*b,x*c,by intro t;simp only [ha];ring⟩
theorem Quad.div (hf : Quad f) (x : ℝ) : Quad (fun t => f t/x) := by
  obtain ⟨a,b,c,ha⟩ := hf
  exact ⟨a/x,b/x,c/x,by intro t;simp only [ha];ring⟩
theorem Quad.cubic (hf : Quad f) : Cubic f := by
  obtain ⟨a,b,c,ha⟩ := hf
  exact ⟨a,b,c,0,by intro t;simp only [ha];ring⟩
theorem Lin.byQuad (hf : Lin f) (hg : Quad g) : Cubic (fun t => f t*g t) := by
  obtain ⟨a,b,ha⟩ := hf
  obtain ⟨c,d,e,hc⟩ := hg
  exact ⟨a*c,a*d+b*c,a*e+b*d,b*e,by intro t; simp only [ha,hc]; ring⟩
theorem Cubic.add (hf : Cubic f) (hg : Cubic g) : Cubic (fun t => f t+g t) := by
  obtain ⟨a,b,c,d,ha⟩ := hf
  obtain ⟨e,h,i,j,he⟩ := hg
  exact ⟨a+e,b+h,c+i,d+j,by intro t;simp only [ha,he];ring⟩
theorem Cubic.sub (hf : Cubic f) (hg : Cubic g) : Cubic (fun t => f t-g t) := by
  obtain ⟨a,b,c,d,ha⟩ := hf
  obtain ⟨e,h,i,j,he⟩ := hg
  exact ⟨a-e,b-h,c-i,d-j,by intro t;simp only [ha,he];ring⟩

def samples (F : ℚ → ℚ) : List ℚ :=
  let a := F 0
  let d := F 1
  let x := 27*F (1/3)-8*a-d
  let y := 27*F (2/3)-a-8*d
  [a,(2*x-y)/6,(2*y-x)/6,d]

theorem Cubic.bernstein {F : ℚ → ℚ} (h : Cubic f)
    (bridge : ∀ t : ℚ, (F t:ℝ) = f t)
    (test : Bernstein.check (samples F) = true) {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1) :
    0 ≤ f t := by
  apply Bernstein.certify _ test hl hu
  obtain ⟨a,b,c,d,hc⟩ := h
  simp only [samples,Bernstein.eval,List.length_nil,List.length_cons]
  push_cast
  simp only [bridge,hc]
  push_cast
  ring

def interp {K : Type*} [Field K] (a b t : K) := (1-t)*a+t*b
theorem linear_path (a b : ℝ) : Lin (interp a b) := ⟨a,b-a,by intro;unfold interp;ring⟩

theorem path {a b x : ℝ} (hab : a < b) (ha : a ≤ x) (hb : x ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ interp a b t = x := by
  have hp := sub_pos.mpr hab
  refine ⟨(x-a)/(b-a),div_nonneg (sub_nonneg.mpr ha) hp.le,
    (div_le_one hp).mpr (by linarith),?_⟩
  unfold interp
  linarith only [div_mul_cancel₀ (x-a) hp.ne']

end
end L128.Curve
#print axioms L128.Curve.Cubic.bernstein

