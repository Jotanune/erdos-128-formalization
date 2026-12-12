import Projection.Quote
import Projection.Blend
import Projection.UnitSlot

namespace L128.Bound23.Price.Projection
open Erdos128 Host Host.Plain Flags
open scoped Classical
noncomputable section
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
universe u
variable {V : Type u} {G : SimpleGraph V} {w : V → ℝ}


open Universal Universal.Fill Curve.Reserve
namespace Hinge

abbrev Rule := ℕ → ℕ → Bool → Blend
variable {r : ℕ} [Fintype V] {I : Band} {t : ℝ}

def window (I : Band) (t ρ : ℝ) :=
  0≤t ∧ t≤1 ∧ 1000000*ρ≤(1-t)*I.lo+t*I.hi

def signal (G : SimpleGraph V) (w : V→ℝ) (x : Fin r→V) (t : ℝ) (f : Rule) :=
  lawMean w fun a=>lawMean w fun b=>
    (f (draw G x a) (draw G x b) (decide (G.Adj a b))).eval t

def weighted (r q : ℕ) (f : Rule) : Rule :=
  fun a b e=>Blend.weighted r q (f a b e)

theorem weighted_signal {q : ℕ} (hw : Normalized w) (x : Fin r→V)
    (ht : 0≤t) (ht' : t≤1)
    (h : 0<q) (p : ℕ) {f : Rule}
    (hs : 0≤signal G w x t f) : 0≤signal G w x t (weighted p q f) := by
  refine le_trans (mul_nonneg (by positivity : 0≤(p:ℝ)/q) hs) ?_
  unfold signal weighted
  rw [←lawMean_smul]
  apply mean_mono hw.1
  intro i
  rw [←lawMean_smul]
  exact mean_mono hw.1 (fun _=>Blend.weighted_le p h _ ht ht')

namespace OptionField
variable {f : OptionField}
theorem clear (bcl : Selection.Partitions.{u}) (s : Scope G w) (x : Fin r→V)
    (ht : window I t (density G w)) (h : f.good r I=true) :
    0 ≤ signal G w x t f.route := by
  obtain ⟨hl,hu,he⟩:=ht
  have hh:=h
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨⟨_,_,hη,hv,_,hz⟩,_⟩:=hh
  let v : Fin r:=⟨f.root,hv⟩
  have hm (i : V) : f.rL t (draw G x i)=
      tangent ((f.η:ℝ)/10000) ((f.r:ℝ)/10000) (f.U t)
        (if G.Adj (x v) i then f.rP t (draw G x i) else 0) := by
    rw [rL,show f.root=v.val from rfl]
    simp only [draw_bit]
  have hw:=sum_pos h hl hu
  let ρ:=((1-t)*I.lo+t*I.hi)/1000000
  have hρ : density G w≤ρ := by unfold ρ;linarith only [he]
  have hs:= (mul_le_mul_of_nonneg_left (sub_le_sub hρ (le_refl (4*(23/1000)))) hw.le).trans
      (density_bound h hl hu (ρ:=ρ) (by unfold ρ;ring))
  have hη' : (f.η:ℝ)/10000≤1 := (div_le_iff₀ (by norm_num : (0:ℝ)<10000)).mpr
    (by rw [one_mul];exact_mod_cast hη)
  have he' : (0:ℝ)<f.sR := by unfold sR;positivity
  have ok:=paid_entry bcl s (x v) (by positivity : 0≤(f.η:ℝ)/10000)
    hη' he' hw (fun i=>rP_le f hl hu (draw G x i)) hs (r:=(f.r:ℝ)/10000)
  simp only [signal,route,ticket_eq,route_entry,pair,hm,lawMean_smul]
  exact mul_nonneg (by positivity) ok

def debit (f : OptionField) := weighted f.price f.den f.route

theorem paid (bcl : Selection.Partitions.{u}) (s : Scope G w) (x : Fin r→V)
    (ht : window I t (density G w)) (h : f.good r I=true) :
    0 ≤ signal G w x t f.debit := by
  have hq:=h
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at hq
  exact weighted_signal s.hw x ht.1 ht.2.1 hq.1.2.2.2.2.1 _ (clear bcl s x ht h)
end OptionField
end Hinge

end
end L128.Bound23.Price.Projection
#print axioms L128.Bound23.Price.Projection.Hinge.weighted_signal
#print axioms L128.Bound23.Price.Projection.Hinge.OptionField.clear
#print axioms L128.Bound23.Price.Projection.Hinge.OptionField.paid
