import Density.Sound
import Colours.Graph
import Tariff.Main

/-! Eliminate the remaining analytic input by the finite tariff verification. Dilation is applied to the intensities only. -/
namespace L128.Density
open Erdos128 Finset L128.Colours L128.Flags
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g : V → ℝ}


theorem certified : Certified.{u} := L128.Tariff.rates_valid

theorem Kit.threshold_actual {d : Kit} (hd : d.Ready) (neg : Negative d.score)
    (sc : Scene G w A) (high : High A w (1/50)) : 7751/40000 < rho A w :=
  Kit.threshold hd neg certified sc high

theorem Kit.scaled {d : Kit} (hd : d.Ready) (neg : Negative d.score)
    (h : Scene G w A) {b : ℝ} (hb : 1/50≤b) (high : b≤beta A w) :
    (7751/800)*b < rho A w := by
  obtain ⟨_,_,_,ha⟩:=attained A h.hw
  have hpos : 0<50*b:= by linarith
  have hup : 1/(50*b)≤1:=(div_le_one hpos).mpr (by linarith)
  have hlo : 0≤1/(50*b):=by positivity
  have H : High (dilate (1/(50*b)) A) w (1/50) := by
    intro f hf
    rw [E_dilate,div_mul_eq_mul_div,one_mul,le_div_iff₀ hpos]
    linarith only [high,ha f hf]
  have ok:=Kit.threshold_actual hd neg (h.dilate hlo hup) H
  rw [rho_dilate,div_mul_eq_mul_div,one_mul,lt_div_iff₀ hpos] at ok
  linarith only [ok]

theorem Kit.half {d : Kit} (hd : d.Ready) (neg : Negative d.score)
    (sc : Scene G w A) (low : rho A w≤7751/40000) :
    ∃ f,PhysicalHalf w f ∧ E A f<1/50 := by
  by_contra! hno
  exact low.not_gt (Kit.threshold_actual hd neg sc hno)

theorem Kit.graph_case {d : Kit} (hd : d.Ready) (neg : Negative d.score)
    (tf : TriangleFree G) (hw : Normalized w)
    (low : 2*energy G w≤7751/40000) : HasCheapHalf G w (1/50) := by
  rw [← adjacency_rho] at low
  obtain ⟨f,hf,he⟩:=Kit.half hd neg (adjacency_scene tf hw) low
  exact ⟨f,hf,(adjacency_energy G f).symm.trans_lt he⟩

theorem Kit.discrete {W : Type} [Fintype W] {H : SimpleGraph W}
    {d : Kit} (hd : d.Ready) (neg : Negative d.score)
    (tf : TriangleFree H) (hn : 0<Fintype.card W)
    (he : 80000*H.edgeSet.ncard≤7751*Fintype.card W^2) :
    ∃ D : Finset W,D.card=Fintype.card W/2 ∧
      50*(H.induce (D:Set W)).edgeSet.ncard<Fintype.card W^2 := by
  have hn' : 0<(Fintype.card W:ℝ) := by exact_mod_cast hn
  have he' : (80000:ℝ)*H.edgeSet.ncard≤7751*(Fintype.card W:ℝ)^2 := by exact_mod_cast he
  have hl : 2*energy H (L128.Round.uniform W)≤7751/40000 := by
    rw [L128.Round.uniform_energy]
    field_simp
    apply (div_le_iff₀ (sq_pos_of_pos hn')).mpr
    linarith only [he']
  obtain ⟨D,hD,hf⟩:=L128.Round.finite_strict hn
    (Kit.graph_case hd neg tf (L128.Round.normalized hn) hl)
  refine ⟨D,hD,?_⟩
  exact_mod_cast (show 50*((H.induce (D:Set W)).edgeSet.ncard:ℝ)<(Fintype.card W:ℝ)^2 by
    linarith only [hf])

end
end L128.Density
#print axioms L128.Density.certified
#print axioms L128.Density.Kit.threshold_actual
#print axioms L128.Density.Kit.scaled
#print axioms L128.Density.Kit.graph_case
#print axioms L128.Density.Kit.discrete
