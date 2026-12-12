import Chambers.Types

/-! The cache is indexed by two class numbers and a bit. The proof checks
the index arithmetic and the meaning of common root signatures. -/
namespace L128.Bound23.Price.Chambers
open Erdos128 Host Flags
open scoped Classical
set_option maxHeartbeats 1300000

def Shape.common (s : Shape) (u v : ℕ) :=
  (List.range s.roots).any (fun i => u.testBit i && v.testBit i)

def Profile.valid (p : Profile) (d : ℕ) : Prop :=
  0 ≤ p.P ∧ 0 ≤ p.U ∧ p.P+p.U ≤ d ∧ 0 ≤ p.A ∧ p.A ≤ p.P ∧
  -(d:ℤ) ≤ p.Q ∧ p.Q ≤ d

instance (p : Profile) (d : ℕ) : Decidable (p.valid d) := by
  unfold Profile.valid; infer_instance

def Shape.test (s : Shape) : Bool :=
  decide (0 < s.half ∧ s.roots ≤ 6) &&
  each 64 fun u =>
    let p := s.item u
    decide (s.code u < s.dim ∧ p.valid s.d) && each 64 fun v =>
      let q := s.item v
      decide ((0 < p.A ∧ 0 < q.A ∨ p.A < p.P ∧ q.A < q.P) → s.common u v = true)

structure Shape.Valid (s : Shape) : Prop where
  half : 0 < s.half
  size : s.roots ≤ 6
  cls : ∀ i < 64, s.code i < s.dim
  compatible : ∀ i < 64, (s.item i).valid s.d
  common : ∀ i < 64, ∀ j < 64,
    (0 < (s.item i).A ∧ 0 < (s.item j).A ∨
     (s.item i).A < (s.item i).P ∧ (s.item j).A < (s.item j).P) →
    s.common i j = true

variable {s : Shape} {f : Ticket} {a b : ℕ}
theorem Shape.checked (h : s.test = true) : s.Valid := by
  simp only [Shape.test,Bool.and_eq_true,each_iff,decide_eq_true_eq] at h
  exact ⟨h.1.1,h.1.2,fun i hi => (h.2 i hi).1.1, fun i hi => (h.2 i hi).1.2,
    fun i hi => (h.2 i hi).2⟩

theorem Shape.Valid.pos (h : s.Valid) : 0 < s.d := Nat.mul_pos (by decide) h.half
theorem Shape.Valid.dim_pos (h : s.Valid) : 0 < s.dim :=
  (Nat.zero_le _).trans_lt (h.cls 0 (by decide))

theorem Shape.Valid.label_lt (h : s.Valid) (ha : a < 64) (hb : b < 64)
    (e : Bool) : s.label a b e < s.width := by
  have ha' := h.cls a ha
  have hb' := h.cls b hb
  have h₁ : s.code b + s.dim*e.toNat < 2*s.dim := by
    cases e <;> simp only [Bool.toNat_false,Bool.toNat_true,Nat.mul_zero,Nat.mul_one] <;> omega
  have h₂ := Nat.mul_le_mul_left s.dim h₁
  rw [Nat.succ_eq_add_one, Nat.mul_add,Nat.mul_one] at h₂
  rw [Shape.label,Shape.width,Nat.mul_comm (2*s.dim) s.dim]
  omega

theorem Shape.Valid.unlabel_eq (h : s.Valid) (ha : a < 64) (hb : b < 64)
    (e : Bool) : s.unlabel (s.label a b e) = s.pair a b e := by
  simp only [unlabel,label,pair,item,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (h.cls _ ha),Nat.mod_eq_of_lt (h.cls _ hb),
    Nat.add_mul_div_left _ _ h.dim_pos,Nat.div_eq_of_lt (h.cls _ ha),
    Nat.div_eq_of_lt (h.cls _ hb),Nat.zero_add]
  cases e <;> rfl

theorem cooked (h : f.shape.Valid) (i : ℕ) (u : Tile)
    (hx : u.x < 64) (hy : u.y < 64) (hz : u.z < 64) (hw : u.w < 64) :
    f.cook.price i u =
    (f.eval (f.shape.pair u.x u.y u.xy) (f.shape.pair u.z u.w u.zw)).node i := by
  simp only [Ticket.cook,Hot.price,Array.getElem?_ofFn,dif_pos (h.label_lt hx hy u.xy),
    dif_pos (h.label_lt hz hw u.zw),Option.getD_some,h.unlabel_eq hx hy,h.unlabel_eq hz hw]

noncomputable section
variable {V : Type*} {G : SimpleGraph V} {w : V → ℝ} {r : ℕ → V}

def sampleFour (n : ℕ) (G : SimpleGraph V) (r : ℕ → V) (u v : V × V) : Tile :=
  ⟨rootMask n G r u.1,rootMask n G r u.2,rootMask n G r v.1,rootMask n G r v.2,
    decide (G.Adj u.1 u.2),decide (G.Adj v.1 v.2)⟩

def onFour [Fintype V] (n : ℕ) (G : SimpleGraph V) (w : V → ℝ) (r : ℕ → V) (F : Tile → ℝ) :=
  lawMean (Flags.productLaw w w) (fun u =>
    lawMean (Flags.productLaw w w) (fun v => F (sampleFour n G r u v)))

theorem mask_lt (n : ℕ) (G : SimpleGraph V) (r : ℕ → V) (u : V) :
    rootMask n G r u < 64 := Nat.mod_lt _ (by decide)

theorem root_bit {u : V} {i : ℕ} (h : s.Valid) (hi : i < s.roots) :
    (rootMask s.roots G r u).testBit i = true ↔ G.Adj (r i) u := by
  let A : Bits := fun i _ => decide (G.Adj (r i) u)
  have he : rootMask s.roots G r u = col A 0 s.roots :=
    signature h.size (fun j _ => by simp [A])
  rw [he,col_bit hi]
  simp [A]

theorem no_edge (h : s.Valid) (tf : TriangleFree G) {u v : V}
    (huv : s.common (rootMask s.roots G r u) (rootMask s.roots G r v) = true) :
    ¬ G.Adj u v := by
  simp only [Shape.common,List.any_eq_true,List.mem_range,Bool.and_eq_true] at huv
  obtain ⟨i,hi,hu,hv⟩ := huv
  intro adj
  exact tf (r i) u v ((root_bit h hi).mp hu) adj ((root_bit h hi).mp hv).symm

end
end L128.Bound23.Price.Chambers
#print axioms L128.Bound23.Price.Chambers.cooked
#print axioms L128.Bound23.Price.Chambers.no_edge
