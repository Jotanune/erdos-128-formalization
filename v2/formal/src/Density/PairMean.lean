import Density.Seed

/-! Bilinear moments conditioned on any fixed initial tuple of sites. The signature may use all but the edge coordinate. -/
namespace L128.Density
open Erdos128 Finset L128.Colours L128.Flags
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  {A : V → V → ℝ} {w f g P U : V → ℝ}

variable {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} {B : Ω → V → V → Bool}

theorem tilt_linear (w : V → ℝ) (p : Ω → ℝ) (r : Mark V Ω)
    (X : ℕ → ℝ) (F : V → ℝ) :
    lawMean (sample w p) (fun z=>X (r.tag z)*F z.1)=lawMean (tilt w p r X) F := by
  rw [sample_fubini]
  simp only [lawMean,tilt,sum_mul,mul_assoc]

theorem fresh_edge (h : Coins G A p B) (w : V → ℝ) (r : Mark V Ω)
    (Y : ℕ → ℝ) (i : V) :
    lawMean (sample w p) (fun z=>Y (r.tag z)*one (B (z.2 r.port) i z.1))
    =D A (tilt w p r Y) i := by
  rw [sample_fubini]
  simp only [D,lawMean]
  refine sum_congr rfl fun j _=>?_
  rw [show (∑ z,iid p 8 z * (Y (r.tag (j,z))*one (B (z r.port) i j))) =
        lawMean (iid p 8) (fun z=>Y (r.tag (j,z))) * A i j from ?_]
  · exact (mul_assoc _ _ _).symm
  rw [←h.mean i j]
  exact fresh_coin h.law r.port (fun z=>Y (r.tag (j,z))) (fun u=>one (B u i j))
    (fun x y=>congrArg Y (r.fresh j x y))

theorem twin_mean {T : Type*} [Fintype T] (m : T → ℝ) (F : T × T → ℝ) :
    lawMean (productLaw m m) F=lawMean m (fun x=>lawMean m (fun y=>F (x,y))) :=
  fubini m m (fun x y=>F (x,y))

theorem joint_edge (h : Coins G A p B) (w : V → ℝ) (r : Mark V Ω) (X Y : ℕ → ℝ) :
    lawMean (twice w p) (fun z=>(X (r.tag z.1)*Y (r.tag z.2))*one (edge B r z))=
    J A (tilt w p r X) (tilt w p r Y) := by
  rw [twice,twin_mean]
  simp only [edge,mul_assoc,lawMean_smul,fresh_edge h]
  exact tilt_linear w p r X (D A (tilt w p r Y))

theorem no_edge (w : V → ℝ) (p : Ω → ℝ) (r : Mark V Ω) (X Y : ℕ → ℝ) :
    lawMean (twice w p) (fun z=>X (r.tag z.1)*Y (r.tag z.2))=
    mass (tilt w p r X)*mass (tilt w p r Y) := by
  rw [←tilt_mass,←tilt_mass]
  exact independent _ _ (fun x=>X (r.tag x)) (fun y=>Y (r.tag y))

theorem coin_mean (h : Coins G A p B) (w : V → ℝ) (r : Mark V Ω) :
    lawMean (twice w p) (fun z=>one (edge B r z))=rho A w := by
  simpa only [one_mul,tilt_one w h.law,rho] using joint_edge h w r (fun _=>1) (fun _=>1)

theorem coin_fst (h : Coins G A p B) (w : V → ℝ) (r : Mark V Ω) (X : ℕ → ℝ) :
    lawMean (twice w p) (fun z=>X (r.tag z.1)*one (edge B r z))=J A (tilt w p r X) w := by
  simpa only [mul_one,tilt_one w h.law] using joint_edge h w r X (fun _=>1)

theorem coin_snd (h : Coins G A p B) (w : V → ℝ) (r : Mark V Ω) (X : ℕ → ℝ) :
    lawMean (twice w p) (fun z=>X (r.tag z.2)*one (edge B r z))=J A w (tilt w p r X) := by
  simpa only [one_mul,tilt_one w h.law] using joint_edge h w r (fun _=>1) X

theorem plain_fst (hw : Normalized w) (hp : Normalized p) (r : Mark V Ω) (X : ℕ → ℝ) :
    lawMean (twice w p) (fun z=>X (r.tag z.1))=mass (tilt w p r X) := by
  simpa only [mul_one,tilt_one w hp,show mass w=1 from hw.2] using no_edge w p r X (fun _=>1)

theorem plain_snd (hw : Normalized w) (hp : Normalized p) (r : Mark V Ω) (X : ℕ → ℝ) :
    lawMean (twice w p) (fun z=>X (r.tag z.2))=mass (tilt w p r X) := by
  simpa only [one_mul,tilt_one w hp,show mass w=1 from hw.2] using no_edge w p r (fun _=>1) X

end
end L128.Density
#print axioms L128.Density.fresh_edge
#print axioms L128.Density.joint_edge
#print axioms L128.Density.coin_mean
