import Price.Store

/- Convert a rational direction to an integral vector by a single strictly
   positive multiplier common to all anchors of the same payment. -/
namespace L128.Bound23.Price
open Erdos128 Host Host.Plain Flags Bank
set_option maxHeartbeats 1700000

def rational (g : ℕ) (u : Point) : Vec ℚ :=
  let b : ℚ := 23/1000
  let d : ℚ := 16*u.p.z
  let s := u.p.s / d
  let k := u.p.K / d
  let a := u.p.A / d
  let h : ℚ := g
  if u.root = 0 then ⟨1,-2*h*k,4*a,-4*h^2*(u.p.c/d),2*(u.p.k/d),0,0,0⟩
  else
    let U := k+2*b
    let V := h*(s-4*b-2*b*(1-4*a)/(1-2*a)^2)
    let R := -2*b/(1-2*a)^2
    ⟨1,-2*h*(s-4*b)+ U*V/k,-8*b+U^2/k,-8*h^2*b+V^2/k,0,V*R/k,U*R/k,R^2/k⟩

noncomputable def Vec.real (x : Vec ℚ) : Vec ℝ :=
  ⟨x.e,x.d,x.p,x.w,x.t,x.m,x.l,x.r⟩

theorem rational_eq (g : ℕ) (u : Point) : (rational g u).real = coefficients g u := by
  by_cases h : u.root = 0 <;>
    simp only [rational,h,if_true,if_false,Vec.real,coefficients,U,V,S,T,R,b,Point.anchor,Point.den,
      Rat.cast_div,Rat.cast_intCast,Rat.cast_natCast,Rat.cast_add,Rat.cast_mul,Rat.cast_neg,
      Rat.cast_sub,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_one,Rat.cast_zero]

def aligned (x : Vec ℤ) (y : Vec ℚ) (k : ℕ) : Bool :=
  decide ((x.e:ℚ) = k*y.e ∧ (x.d:ℚ) = k*y.d ∧ (x.p:ℚ) = k*y.p ∧ (x.w:ℚ) = k*y.w ∧
          (x.t:ℚ) = k*y.t ∧ (x.m:ℚ) = k*y.m ∧ (x.l:ℚ) = k*y.l ∧ (x.r:ℚ) = k*y.r)

theorem aligned_dot {x : Vec ℤ} {y : Vec ℚ} {k : ℕ} (h : aligned x y k = true) (v : Vec ℤ) :
    (v.dot x:ℝ) = k*v.atReal y.real := by
  rw [aligned,decide_eq_true_eq] at h
  obtain ⟨he,hd,hp,hw,ht,hm,hl,hr⟩ := h
  have move {i : ℤ} {q : ℚ} (hi : (i:ℚ) = k*q) : (i:ℝ) = k * (q:ℝ) := by
    exact_mod_cast congrArg (fun z : ℚ => (z:ℝ)) hi
  simp only [Vec.dot,Vec.atReal,Vec.real,Int.cast_add,Int.cast_mul,
    move he,move hd,move hp,move hw,move ht,move hm,move hl,move hr]
  ring

structure Anchor where
  slot : ℕ
  plan : Vec ℤ

def Anchor.verified (x : Anchor) (t : Layout) (id k : ℕ) (u : Point) : Bool :=
  let r := lookup t x.slot
  decide (x.slot < 1017 ∧ r.id = id ∧ r.mark = u.root) &&
    aligned x.plan (rational (table id).g u) k
def Anchor.fee (x : Anchor) (m : Lines) := (fetch m x.slot).dot x.plan

theorem realization {t : Layout} {ms : Records} {i id k : ℕ} {u : Point} {x : Anchor}
    (hc : Statistics 0 410 t ms) (h : x.verified t id k u = true) (hi : i < 410) :
    let f := table id
    pass (edge f.edges) f.roots = true ∧
    (x.fee (ms i):ℝ) = ((k:ℝ)* (4*(f.g:ℝ)^2)) * ((contents f i).map (fun s => charge f s u)).sum := by
  simp only [Anchor.verified,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hs,he,hm⟩,ha⟩ := h
  have H := hc i (Nat.zero_le i) hi _ hs
  simp only [he,hm] at H
  refine ⟨H.1,?_⟩
  rw [Anchor.fee,aligned_dot ha,rational_eq,H.2 u rfl,← mul_assoc]

end L128.Bound23.Price
#print axioms L128.Bound23.Price.realization
