import Colours.Physical
import Universal.Finite

namespace L128.Colours
open Erdos128 Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ} {χ : V → Fin 3}


def adjacency (G : SimpleGraph V) (x y : V) : ℝ := if G.Adj x y then 1 else 0

theorem adjacency_scene (tf : TriangleFree G) (hw : Normalized w) :
    Scene G w (adjacency G) where
  tf:=tf
  hw:=hw
  sym i j := by simp only [adjacency,G.adj_comm i j]
  lo i j := by unfold adjacency; split <;> norm_num
  hi i j := by unfold adjacency; split <;> norm_num
  off i j he := by simp [adjacency,he]

theorem adjacency_energy (G : SimpleGraph V) (f : V → ℝ) :
    E (adjacency G) f=energy G f := by
  unfold E J D lawMean energy
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases e : G.Adj i j <;> simp [adjacency,e]

theorem adjacency_rho (G : SimpleGraph V) (w : V → ℝ) :
    rho (adjacency G) w=2*energy G w := by
  rw [← adjacency_energy]
  change rho (adjacency G) w=2*(rho (adjacency G) w/2)
  ring

theorem support_case {S : Dossier} (hs : S.Valid) (doneQ : Terminal (expense S.weighted))
    (h : Scene G w A) (c : Proper G χ) (low : rho A w≤goal) :
    ∃ f,PhysicalHalf w f ∧ E A f<1/50 := by
  by_contra! hno
  exact low.not_gt (criterion hs doneQ h c hno)

theorem graph_case {S : Dossier} (hs : S.Valid) (doneQ : Terminal (expense S.weighted))
    (tf : TriangleFree G) (hw : Normalized w) (c : Proper G χ)
    (low : 2*energy G w≤goal) : HasCheapHalf G w (1/50) := by
  rw [← adjacency_rho] at low
  obtain ⟨f,hf,he⟩:=support_case hs doneQ (adjacency_scene tf hw) c low
  exact ⟨f,hf,(adjacency_energy G f).symm.trans_lt he⟩

theorem discrete_case {W : Type} [Fintype W] {H : SimpleGraph W} {colour : W→Fin 3}
    {S : Dossier} (hs : S.Valid) (doneQ : Terminal (expense S.weighted))
    (tf : TriangleFree H) (c : Proper H colour)
    (hn : 0<Fintype.card W)
    (he : 40000*H.edgeSet.ncard≤4859*Fintype.card W^2) :
    ∃ D : Finset W,D.card=Fintype.card W/2 ∧
      50*(H.induce (D:Set W)).edgeSet.ncard<Fintype.card W^2 := by
  have hn' : 0<(Fintype.card W:ℝ) := by exact_mod_cast hn
  have he' : (40000:ℝ)*H.edgeSet.ncard≤4859*(Fintype.card W:ℝ)^2 := by exact_mod_cast he
  have hl : 2*energy H (L128.Round.uniform W)≤goal := by
    rw [L128.Round.uniform_energy]
    unfold goal
    field_simp
    apply (div_le_iff₀ (sq_pos_of_pos hn')).mpr
    linarith only [he']
  obtain ⟨D,hD,hf⟩:=L128.Round.finite_strict hn
    (graph_case hs doneQ tf (L128.Round.normalized hn) c hl)
  refine ⟨D,hD,?_⟩
  exact_mod_cast (show 50*((H.induce (D:Set W)).edgeSet.ncard:ℝ)<(Fintype.card W:ℝ)^2 by
    linarith only [hf])

end
end L128.Colours
#print axioms L128.Colours.adjacency_energy
#print axioms L128.Colours.graph_case
#print axioms L128.Colours.discrete_case
