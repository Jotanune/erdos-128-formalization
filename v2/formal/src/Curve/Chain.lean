import Curve.Slices

/- A step can cite only pieces already established or the elementary
2/25 profile. Neither overlap at endpoints nor a degenerate input weight
requires a choice of one-sided limit. -/
namespace L128.Curve
open Erdos128 Universal Cover
set_option maxHeartbeats 1500000

structure Link where
  old : Piece
  parts : List Slice

structure Stage where
  newStep : Step
  links : List Link

def Piece.start (k : Piece) : Bool :=
  decide (0 ≤ k.coeff ∧ k.band.hi ≤ 1/5 ∧ k.coeff*(1-k.band.lo) ≤ 4*(23/1000))

def Link.ok (a : Step) (ks : List Piece) (y : Link) : Bool :=
  decide (y.old ∈ ks ∨ y.old.coeff = 2/25) &&
  Cover.check a.piece.band.lo a.piece.band.hi (y.parts.map Slice.band) &&
  y.parts.all (fun s => s.check a y.old)

def Stage.ok (ks : List Piece) (a : Stage) : Bool :=
  a.newStep.check && Cover.check 0 1 (a.links.map (fun x => x.old.band)) &&
  a.links.all (Link.ok a.newStep ks)

def verify (ks : List Piece) : List Stage → Bool
  | [] => true
  | a::as => a.ok ks && verify (ks ++ [a.newStep.piece]) as

def history (ks : List Piece) : List Stage → List Piece
  | [] => ks
  | a::as => history (ks ++ [a.newStep.piece]) as

noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {H w : V → ℝ}
variable {u v : ℝ} {a : Stage} {y : Link} {k : Piece} {ks : List Piece} {ss : List Stage}

def Lower (G : SimpleGraph V) (w : V → ℝ) (k : Piece) :=
  ∀ {H : V → ℝ} {u : ℝ}, Subweight w H → (∑ i,H i) = mass u →
    0 ≤ u → u ≤ 1 → Holds k.band u → level (k.coeff:ℝ) u ≤ 2*energy G H

def Proved (G : SimpleGraph V) (w : V → ℝ) (ks : List Piece) :=
  ∀ k ∈ ks, Lower G w k

theorem start_sound (tf : TriangleFree G) (ce : NoCheapHalf G w (23/1000))
    (h : ks.all Piece.start = true) : Proved G w ks := by
  intro k hk H u hH hm hu _ hmemb
  have hh := List.all_eq_true.mp h k hk
  rw [Piece.start,decide_eq_true_eq] at hh
  have hu' : (k.band.hi:ℝ) ≤ ((1/5:ℚ):ℝ) := by exact_mod_cast hh.2.1
  push_cast at hu'
  apply small_start tf ce hH hm hu (hmemb.2.trans hu')
  apply le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hmemb.1 1)
    (show (0:ℝ) ≤ k.coeff by exact_mod_cast hh.1))
  have hl : ((k.coeff*(1-k.band.lo):ℚ):ℝ) ≤ ((4*(23/1000):ℚ):ℝ) := by exact_mod_cast hh.2.2
  push_cast at hl
  exact hl

theorem Stage.sound (tf : TriangleFree G) (ce : NoCheapHalf G w (23/1000))
    (prev : Proved G w ks) (ha : a.ok ks = true) : Lower G w a.newStep.piece := by
  simp only [Stage.ok,Bool.and_eq_true] at ha
  obtain ⟨⟨hs,hc⟩,hl⟩ := ha
  intro H u hH hm _ _ hu
  obtain ⟨hu₀,hu₁,hp,hm',ht⟩ := Step.sound hs hu
  apply improve tf ce hH hm hu₀ hp hm' ht
  intro K v hK hv hv₀ hv'
  have hv₁ := hv'.trans hu₁
  obtain ⟨b,hb,hvb⟩ := Cover.sound hc (x:=v) (by simpa using hv₀) (by simpa using hv₁)
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hb
  have h := List.all_eq_true.mp hl z hz
  simp only [Link.ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hk,hh⟩,hgood⟩ := h
  obtain ⟨p,hp',hup⟩ := Cover.sound hh hu.1 hu.2
  obtain ⟨s,hps,rfl⟩ := List.mem_map.mp hp'
  refine ⟨z.old.coeff,?_,Slice.sound (List.all_eq_true.mp hgood s hps) hu₀.le hup hvb⟩
  rcases hk with h|h
  · exact prev _ h hK hv hv₀ hv₁ hvb
  · rw [h]; push_cast
    exact base_start tf ce hK hv hv₀ hv₁

theorem chain_sound (tf : TriangleFree G) (ce : NoCheapHalf G w (23/1000))
    (prev : Proved G w ks) (h : verify ks ss = true) :
    Proved G w (history ks ss) := by
  induction ss generalizing ks with
  | nil => exact prev
  | cons a rest ih =>
    rw [verify,Bool.and_eq_true] at h
    apply ih _ h.2
    intro k hk
    simp only [List.mem_append,List.mem_singleton] at hk
    rcases hk with hk|rfl
    · exact prev _ hk
    · exact Stage.sound tf ce prev h.1

theorem choose {ks : List Piece} (prev : Proved G w ks)
    (h : Cover.check 0 1 (ks.map Piece.band) = true)
    (hH : Subweight w H) (hm : ∑ i,H i = mass u) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    ∃ k ∈ ks, Holds k.band u ∧ level (k.coeff:ℝ) u ≤ 2*energy G H := by
  obtain ⟨b,hb,hb'⟩ := Cover.sound h (x:=u) (by simpa using hu) (by simpa using hu')
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hb
  exact ⟨k,hk,hb',prev _ hk hH hm hu hu' hb'⟩

end
end L128.Curve
#print axioms L128.Curve.start_sound
#print axioms L128.Curve.chain_sound

