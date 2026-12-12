import Colours.Separation
import Bound23.Minimum

namespace L128.Colours
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ} {χ : V → Fin 3}


def beta (A : V → V → ℝ) (w : V → ℝ) : ℝ :=
  sInf (E A '' {f | PhysicalHalf w f})

theorem E_continuous (A : V → V → ℝ) : Continuous (E A) := by
  unfold E J D lawMean
  fun_prop

theorem attained (A : V → V → ℝ) (hw : Normalized w) :
    ∃ f,PhysicalHalf w f ∧ E A f=beta A w ∧ High A w (beta A w) := by
  have hn : {f | PhysicalHalf w f}.Nonempty :=
    ⟨proportionalHalf w,proportionalHalf_feasible hw⟩
  obtain ⟨f,hf,hm⟩:=(L128.Bound23.compact w).exists_isMinOn hn (E_continuous A).continuousOn
  have hl : ∀ b∈E A '' {f | PhysicalHalf w f}, E A f≤b := by
    rintro _ ⟨g,hg,rfl⟩
    exact hm hg
  have eq : E A f=beta A w :=
    le_antisymm (le_csInf (hn.image _) hl) (csInf_le ⟨_,hl⟩ ⟨f,hf,rfl⟩)
  exact ⟨f,hf,eq,fun g hg=>eq.symm.trans_le (hm hg)⟩

def dilate (x : ℝ) (A : V → V → ℝ) (v u : V) := x*A v u

theorem rho_dilate (A : V → V → ℝ) (f : V → ℝ) (x : ℝ) :
    rho (dilate x A) f=x*rho A f := by
  unfold rho J D dilate
  simp only [lawMean_smul]

theorem E_dilate (A : V → V → ℝ) (f : V → ℝ) (x : ℝ) :
    E (dilate x A) f=x*E A f := by
  change rho (dilate x A) f/2=x*(rho A f/2)
  rw [rho_dilate,mul_div_assoc]

theorem Scene.dilate (h : Scene G w A) {x : ℝ} (hx : 0≤x) (hu : x≤1) :
    Scene G w (L128.Colours.dilate x A) where
  tf:=h.tf
  hw:=h.hw
  sym i j := congrArg (x*·) (h.sym i j)
  lo i j := mul_nonneg hx (h.lo i j)
  hi i j := mul_le_one₀ hu (h.lo i j) (h.hi i j)
  off i j he := by simp [L128.Colours.dilate,h.off i j he]

/-- The finite inequality uses the unnormalized sum of 6! times 3!
fees and the edge density of a single unordered pair. Put them into
the same random-permutation law before adding the density charge. -/
def Dossier.weighted (S : Dossier) : Bill := fun v=>(S.fee v).mul 4320

theorem Dossier.paid {S : Dossier} (hs : S.Valid)
    {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {B : Reader V Ω} {θ : V → ℝ}
    (h : Setting G w A χ θ p B) : Earns w p χ θ B S.weighted := by
  unfold Earns bill weighted
  simp only [pay_mul,Int.cast_ofNat,lawMean_smul]
  exact mul_nonneg (by norm_num) (Dossier.positive hs h)

theorem criterion {S : Dossier} (hs : S.Valid) (doneQ : Terminal (expense S.weighted))
    (h : Scene G w A) (c : Proper G χ) (cost : High A w (1/50)) : goal<rho A w := by
  by_contra! hlow
  have ho : Obstruction G w A := ⟨h,cost,hlow.trans (by unfold goal ceiling; norm_num)⟩
  obtain ⟨p,B,hp⟩:=exists_coins h
  obtain ⟨θ,hθ⟩:=profile ho c
  have ctx : Setting G w A χ θ p B:=⟨ho,c,hθ,hp⟩
  apply impossible ctx doneQ
  intro τ
  exact paid_expense (ctx.relabel τ) (Dossier.paid hs (ctx.relabel τ)) hlow

theorem scaled {S : Dossier} (hs : S.Valid) (doneQ : Terminal (expense S.weighted))
    (h : Scene G w A) (c : Proper G χ) {b : ℝ}
    (hb : 1/50≤b) (high : b≤beta A w) :
    50*b*goal < rho A w := by
  obtain ⟨_,_,_,ha⟩:=attained A h.hw
  have hpos : 0<50*b:= by linarith
  have hup : 1/(50*b)≤1:=(div_le_one hpos).mpr (by linarith)
  have hlo : 0≤1/(50*b):=by positivity
  have H : High (dilate (1/(50*b)) A) w (1/50) := by
    intro f hf
    rw [E_dilate,div_mul_eq_mul_div,one_mul,le_div_iff₀ hpos]
    linarith only [high,ha f hf]
  have ok:=criterion hs doneQ (h.dilate hlo hup) c H
  rw [rho_dilate,div_mul_eq_mul_div,one_mul,lt_div_iff₀ hpos] at ok
  rwa [mul_comm (50*b)]

end
end L128.Colours
#print axioms L128.Colours.attained
#print axioms L128.Colours.criterion
#print axioms L128.Colours.scaled
