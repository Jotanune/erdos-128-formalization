import Accord.Translate

/- Ordered pairs are counted twice relative to the stored primitive
with its common divisor removed. The divisor in a witness accounts
for both conventions and is compared to the actual packed entries. -/
namespace L128.Bound23.Lanes.Accord
open Erdos128 Host Host.Plain Universal Universal.Terminal Universal.Nodes Cover
set_option maxHeartbeats 1500000

structure Scale where
  T : ℕ
  L : ℕ
  H : ℕ

def Scale.valid (p : Scale) (s : Slab) : Bool :=
  decide (0 < p.T ∧ (p.T:ℚ)*s.support.lo = p.L ∧ (p.T:ℚ)*s.support.hi = p.H)

def edgePlane : Plane := ⟨⟨38,true,1,0⟩,⟨0,false,0,0⟩⟩

def stepPlane (p : Scale) (a f k : ℕ) : Plane :=
  ⟨⟨k,true,f*p.T,0⟩,⟨k,false,f*a,0⟩⟩

def quadPlane (p : Scale) : Plane :=
  ⟨⟨38,true,15*(p.L+p.H)*p.T,0⟩,⟨39,true,p.T*p.T,840*p.L*p.H⟩⟩

def stepAt (j : ℕ) (f : Plane) (i : ℕ) := if i=j then f else Plane.zero

def joinAt (p : Scale) (m j k i : ℕ) : Plane :=
  if i=j then stepPlane p p.L (m-j) k else stepAt (j+1) (stepPlane p p.H (j+1) k) i

inductive Mechanism
  | objective
  | lower (j k : ℕ)
  | upper (j k : ℕ)
  | quadratic (j : ℕ)
  | link (j k : ℕ)

def Mechanism.act (p : Scale) (m : ℕ) : Mechanism → ℕ → Plane
  | .objective => fun _ => edgePlane
  | .lower j k => stepAt j (stepPlane p p.L 1 k)
  | .upper j k => stepAt j (stepPlane p p.H 1 k).flip
  | .quadratic j => stepAt j (quadPlane p)
  | .link j k => joinAt p m j k

def Mechanism.allowed (m : ℕ) (x : Term) (g : ℕ) : Mechanism → Bool
  | .objective => decide (x.group = 0 ∧ x.ident = 0 ∧ x.den = 28 ∧ g = 2)
  | .lower j k => decide (x.group = 1 ∧ x.ident = 2*k ∧ k < 38 ∧ j ≤ m ∧ x.negative = false)
  | .upper j k => decide (x.group = 1 ∧ x.ident = 2*k+1 ∧ k < 38 ∧ j ≤ m ∧ x.negative = false)
  | .quadratic j => decide (x.group = 1 ∧ x.ident = 76 ∧ j ≤ m ∧ x.negative = false)
  | .link j k => decide (x.group = 2 ∧ x.ident = k ∧ k < 38 ∧ j < m)

structure Claim where
  g : ℕ
  useCase : Mechanism

def Claim.check (b : Board) (s : Slab) (p : Scale) (x : Term) (h : Claim) : Bool :=
  decide (0 < h.g ∧ h.g < divisorMax ∧ 0 < x.den) &&
    h.useCase.allowed (s.panel.nodes-1) x h.g &&
    each s.panel.nodes (fun i => align b s x i h.g (h.useCase.act p (s.panel.nodes-1) i))

def target (x : Term) : ℤ := if x.group = 0 then x.multiplier else 0

noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ}
variable {b : Board} {s : Slab} {x : Term} {p : Scale} {i j g k : ℕ}

theorem scaled_endpoints (h : p.valid s = true) :
    0 < (p.T:ℝ) ∧ (p.T:ℝ)*s.support.lo = p.L ∧ (p.T:ℝ)*s.support.hi = p.H := by
  rw [Scale.valid,decide_eq_true_eq] at h
  exact ⟨by exact_mod_cast h.1,by exact_mod_cast h.2.1,by exact_mod_cast h.2.2⟩

theorem edge_eval (hb : b.Valid) (tf : TriangleFree G) (hw : Normalized w) :
    edgePlane.eval b tf w = 56*density G w := by
  simp [Plane.eval,edgePlane,Side.eval,Board.edges hb tf hw]

theorem step_eval (hb : b.Valid) (tf : TriangleFree G) (hw : Normalized w)
    (hk : k < 38) {a : ℕ} {e : ℚ} (ha : (p.T:ℝ)*e = a) (f : ℕ) :
    (stepPlane p a f k).eval b tf w =
      (f:ℝ)*(density G w - e)*((p.T:ℝ)*mean tf w (b.col k false)) := by
  simp only [Plane.eval,stepPlane,Side.eval,Nat.cast_mul,Nat.cast_zero,add_zero]
  rw [Board.factor hb (by omega : k < 40) tf hw,← ha]
  ring

theorem quadratic_eval (hb : b.Valid) (tf : TriangleFree G) (hw : Normalized w)
    (hp : p.valid s = true) :
    (quadPlane p).eval b tf w =
      840*(p.T:ℝ)^2 * (density G w - s.support.lo) * (s.support.hi-density G w) := by
  obtain ⟨_,hl,hh⟩ := scaled_endpoints hp
  simp only [Plane.eval,quadPlane,Side.eval,Board.edges hb tf hw,Board.disjoint_pairs hb tf hw]
  push_cast
  rw [← hl,← hh]
  ring

theorem one_bill (b : Board) (tf : TriangleFree G) (w : V → ℝ)
    (f : Plane) (hj : j < s.panel.nodes) :
    bill b s tf w (stepAt j f) =
    prob (s.panel.nodes-1) (atDensity s (density G w)) j * f.eval b tf w := by
  rw [bill,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · simp [stepAt]
  · intro i _ h
    rw [stepAt,if_neg h,Plane.zero_eval,mul_zero]

theorem two_bill (b : Board) (tf : TriangleFree G) (w : V → ℝ)
    (p : Scale) (hj : j < s.panel.nodes-1) (k : ℕ) :
    let m := s.panel.nodes-1
    let t := atDensity s (density G w)
    bill b s tf w (joinAt p m j k) =
      prob m t j * (stepPlane p p.L (m-j) k).eval b tf w +
      prob m t (j+1) * (stepPlane p p.H (j+1) k).eval b tf w := by
  let m := s.panel.nodes-1
  let f := stepPlane p p.L (m-j) k
  let g := stepPlane p p.H (j+1) k
  have E (i : ℕ) : (joinAt p m j k i).eval b tf w =
      (stepAt j f i).eval b tf w + (stepAt (j+1) g i).eval b tf w := by
    by_cases h : i=j
    · subst i
      simp [joinAt,stepAt,Plane.zero_eval,f]
    · simp [joinAt,stepAt,h,Plane.zero_eval,g]
  dsimp only
  rw [← one_bill b tf w f (by omega : j < s.panel.nodes),
      ← one_bill b tf w g (by omega : j+1 < s.panel.nodes)]
  unfold bill
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add]
  exact congrArg (fun z : ℝ => prob m (atDensity s (density G w)) i * z) (E i)

theorem objective_bill (hb : b.Valid) (tf : TriangleFree G) (hw : Normalized w)
    (hn : 0 < s.panel.nodes) :
    bill b s tf w (fun _ => edgePlane) = 56*density G w := by
  have H := Nodes.mass (s.panel.nodes-1) (atDensity s (density G w))
  rw [Nat.sub_add_cancel hn] at H
  simp only [bill,edge_eval hb tf hw,← Finset.sum_mul,H,one_mul]

theorem link_bill (hb : b.Valid) (tf : TriangleFree G) (hw : Normalized w)
    (hp : p.valid s = true) (hle : s.support.lo < s.support.hi)
    (hj : j < s.panel.nodes-1) (hk : k < 38) :
    bill b s tf w (joinAt p (s.panel.nodes-1) j k) = 0 := by
  obtain ⟨_,hl,hh⟩ := scaled_endpoints hp
  have ht := sub_pos.mpr (show (s.support.lo:ℝ) < s.support.hi by exact_mod_cast hle)
  let t := atDensity s (density G w)
  have he : density G w - s.support.lo = t * (s.support.hi-s.support.lo) := by
    unfold t atDensity
    rw [div_mul_cancel₀ _ ht.ne']
  have hu : density G w - s.support.hi = -(1-t)*(s.support.hi-s.support.lo) := by
    linarith only [he]
  rw [two_bill b tf w p hj k,step_eval hb tf hw hk hl,step_eval hb tf hw hk hh,he,hu]
  let r := (s.support.hi-s.support.lo:ℝ)*((p.T:ℝ)*mean tf w (b.col k false))
  have h := congrArg (fun z : ℝ => z*r) (adjacent hj t)
  dsimp only [r,t] at h ⊢
  linarith only [h]

end
end L128.Bound23.Lanes.Accord
#print axioms L128.Bound23.Lanes.Accord.objective_bill
#print axioms L128.Bound23.Lanes.Accord.link_bill
#print axioms L128.Bound23.Lanes.Accord.quadratic_eval

