import Verify.Ceiling
import Universal.Nodes
import Universal.Bound159
import HostData.Plain8

/-! Terminal upper arrays of the received universal certificates.
A graph-side derivation of the exact vector and its componentwise bounds
is still required before this lemma can imply a universal height. -/
namespace L128.Universal.Terminal
open Erdos128 Host Host.Plain Flags Cover Ceiling Nodes

structure Receipt where
  bound : ℚ
  west : Panel
  centre : Panel
  east : Panel

def choose (r : Receipt) (b : Band) : Panel :=
  if b.key = "west" then r.west else if b.key = "centre" then r.centre else r.east

def valid (p : Panel) (m : Nat) : Bool :=
  Ceiling.check p && (p.scale == 10^30) && (p.nodes == m) && (p.hosts == book8.size)

def check (r : Receipt) : Bool :=
  Cover.check (8*r.bound) (1/2) (bands r.bound) &&
  decide (8*r.bound < 59/200) &&
  (valid r.west 2 || valid r.west 3) && valid r.centre 2 && valid r.east 2

theorem data {p : Panel} {m : Nat} (h : valid p m = true) :
    Ceiling.check p = true ∧ p.scale = 10^30 ∧ p.nodes = m ∧ p.hosts = book8.size := by
  simp only [valid,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩

theorem selected {r : Receipt} (hc : check r = true) {b : Band} (hb : b ∈ bands r.bound) :
    let p := choose r b
    Ceiling.check p = true ∧ p.hosts = book8.size ∧ b.lo < b.hi := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨_,hl⟩,hw⟩,hm⟩,he⟩ := hc
  simp only [bands,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl
  · rcases hw with h | h <;> exact ⟨(data h).1,(data h).2.2.2,hl⟩
  · exact ⟨(data hm).1,(data hm).2.2.2,by norm_num⟩
  · exact ⟨(data he).1,(data he).2.2.2,by norm_num⟩

noncomputable section
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {r : Receipt}

def mix (p : Panel) (b : Band) (d : ℝ) (P : Nat → ℝ) (i j : Nat) : ℝ :=
  prob (p.nodes-1) ((d-b.lo)/(b.hi-b.lo)) i * P j

def plain (tf : TriangleFree G) : Chart G ∅ book8 8 := chart cover8 tf (fun _ => rfl)

theorem mixed_law (hw : Normalized w) (c : Chart G ∅ book8 8)
    {p : Panel} (hp : Ceiling.check p = true) (hn : p.hosts = book8.size)
    {b : Band} (h : b.lo < b.hi) (hr : Holds b (density G w)) :
    let D := mix p b (density G w) (c.P w)
    (∀ i < p.nodes, ∀ j < p.hosts, 0 ≤ D i j) ∧ Ceiling.mass p D = 1 := by
  have ht : 0 < (b.hi:ℝ)-b.lo := sub_pos.mpr (by exact_mod_cast h)
  let t := (density G w-b.lo)/(b.hi-b.lo)
  have hl : 0 ≤ t := div_nonneg (sub_nonneg.mpr hr.1) ht.le
  have hu : t ≤ 1 := (div_le_one ht).mpr (sub_le_sub_right hr.2 _)
  have hm : ∑ j ∈ Finset.range p.hosts, c.P w j = 1 := by
    rw [hn]
    simpa only [mul_one,lawMean_const (normalized_iid hw _)] using c.average w (fun _ => 1)
  rw [Ceiling.check,Bool.and_eq_true,decide_eq_true_eq] at hp
  have hi : 0 < p.nodes := hp.1.2.2.1
  have hb : ∑ i ∈ Finset.range p.nodes, prob (p.nodes-1) t i = 1 := by
    simpa only [Nat.sub_add_cancel hi] using Nodes.mass (p.nodes-1) t
  refine ⟨fun i _ j _ => mul_nonneg (Nodes.nonneg hl hu _ _) (c.nonneg hw _),?_⟩
  simp only [Ceiling.mass,mix,← Finset.mul_sum,hm,mul_one]
  exact hb

/-- On the physical graph a positive weighted lower bound cannot coexist
with a certified comparison to the published upper vector. -/
theorem graph_exclusion (hc : check r = true) (tf : TriangleFree G)
    (hw : Normalized w) {b : Band} (hb : b ∈ bands r.bound)
    (hr : Holds b (density G w)) {f : Nat → Nat → ℝ}
    (hu : Dominates (choose r b) f) :
    total (choose r b) (mix (choose r b) b (density G w) ((plain tf).P w)) f < 0 := by
  obtain ⟨hp,hn,hh⟩ := selected hc hb
  obtain ⟨ha,hm⟩ := mixed_law hw (plain tf) hp hn hh hr
  exact exclude hp ha hm hu

/-- Explicit outstanding condition: the lower bound for a graph-derived
vector AND domination by the actual receipt, in each band including endpoints. -/
theorem reduce_to_operators (hc : check r = true) (tf : TriangleFree G) (hw : Normalized w)
    (physics : ∀ b ∈ bands r.bound, Holds b (density G w) → NoCheapHalf G w r.bound →
      ∃ f, Dominates (choose r b) f ∧
        0 ≤ total (choose r b) (mix (choose r b) b (density G w) ((plain tf).P w)) f) :
    HasCheapHalf G w r.bound := by
  have hh := hc
  simp only [check,Bool.and_eq_true] at hh
  have he := hh.1.1.1.1
  refine Universal.reduce tf hw he ?_
  intro b hb hr ce
  obtain ⟨_,hu,hl⟩ := physics b hb hr ce
  exact (graph_exclusion hc tf hw hb hr hu).not_ge hl

end
end L128.Universal.Terminal
#print axioms L128.Universal.Terminal.graph_exclusion
#print axioms L128.Universal.Terminal.reduce_to_operators
