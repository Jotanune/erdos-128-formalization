import PetersenStability.Walsh

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


theorem four_sum (a : ℝ) : ∑ _ : Fin 4,a=4*a := by
  rw [sum_const,card_univ,nsmul_eq_mul]
  norm_num

namespace Encoding

variable {c : Centers G X Y x} (z : Encoding c ε) (p : Near G w X Y ε x y)


def coord (b : Bool) (j : Fin 4) := z.atom (mark b j)
def hue (b : Bool) := ∑j,z.coord b j
def charge (b : Bool) := z.hue b-z.hue (!b)

theorem coord_point (b : Bool) (j : Fin 4) :
    av X (fun v=>point b j (z.word v))=z.coord b j := by
  unfold coord atom vol
  congr 1
  funext u
  simp [ind,point]

theorem spread (b : Bool) (j : Fin 4) :
    min (z.coord b j) (z.coord (!b) j)=z.nearest (mark b j) := by
  unfold coord nearest
  rw [mark_opp]

theorem fourier (b : Bool) (j : Fin 4) :
    4*(z.coord b j-z.coord (!b) j)=z.charge b+
      ∑i, (2*total X z.word (i,mark b j i)-(∑v,X v)) := by
  have E:=congrArg (av X) (funext fun v=>walsh b j (z.word v))
  rw [av_mul,av_sub,z.coord_point,z.coord_point,av_add] at E
  have A:=av_sum X univ (fun j v=>point b j (z.word v)-point (!b) j (z.word v))
  have B:=av_sum X univ (fun i v=>2*light (z.word v) (i,mark b j i)-1)
  rw [A,B] at E
  simp only [av_sub,av_mul,z.coord_point,sum_sub_distrib,av_const (f:=X) rfl,mul_one] at E
  simpa only [charge,hue,total,sum_sub_distrib] using E

include p

theorem hues (b : Bool) : z.hue b+z.hue (!b)=x := by
  have E:=congrArg (av X) (funext fun v=>mark_sum b (z.word v))
  have A (a : Bool):=av_sum X univ (fun i v=>point a i (z.word v))
  rw [av_add,A,A,av_const p.d.first,mul_one] at E
  simp only [z.coord_point] at E
  exact E

theorem noise (b : Bool) (j : Fin 4) :
    |4*(z.coord b j-z.coord (!b) j)-z.charge b|≤1740000*ε := by
  rw [z.fourier,add_sub_cancel_left,p.d.first]
  have E (i : Fin 3) : |2*total X z.word (i,mark b j i)-x|=
      2*|total X z.word (plus i)-x/2| := by
    rw [show 2*total X z.word (i,mark b j i)-x=
      2*(total X z.word (i,mark b j i)-x/2) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      bias_same p.d.first]
  refine le_trans (abs_sum_le_sum_abs _ _) ?_
  simp only [E,←mul_sum]
  linarith only [z.bias]

theorem small_opposite (b : Bool) (hb : 0≤z.charge b) :
    z.hue (!b)≤18540000*ε := by
  have h (j : Fin 4) : z.coord (!b) j ≤ 4635000*ε := by
    have H:=z.small_word p (mark b j)
    rw [←z.spread b j] at H
    rcases min_le_iff.mp H with H|H
    · linarith only [H,hb,(abs_le.mp (z.noise p b j)).1]
    linarith only [H,p.ep]
  have E:=sum_le_sum (s:=univ) (fun j _=>h j)
  rw [four_sum] at E
  unfold hue
  linarith only [E]

theorem light_coord (b : Bool) (hb : 0≤z.charge b) (j : Fin 4) :
    z.coord (!b) j ≤4200000*ε := by
  have Q : z.charge b=x-2*z.hue (!b) := by unfold charge;linarith only [z.hues p b]
  have H := z.small_word p (mark b j)
  rw [←z.spread b j,min_eq_right] at H
  · exact H
  linarith only [Q,z.small_opposite p b hb,(abs_le.mp (z.noise p b j)).1,p.et,p.bounds.narrow.1]

theorem light_hue (b : Bool) (hb : 0≤z.charge b) :
    z.hue (!b)≤16800000*ε := by
  have E:=sum_le_sum (s:=univ) (fun j _=>z.light_coord p b hb j)
  rw [four_sum] at E
  unfold hue
  linarith only [E]

theorem heavy_coord (b : Bool) (hb : 0≤z.charge b) (j : Fin 4) :
    |z.coord b j-1/10|≤14000000*ε := by
  have Q : z.charge b=x-2*z.hue (!b) := by unfold charge;linarith only [z.hues p b]
  have A : 0≤z.coord (!b) j:=z.atom_nn p _
  have B : 0≤z.hue (!b):=sum_nonneg fun j _=>z.atom_nn p _
  have H:=abs_le.mp (z.noise p b j)
  apply abs_le.mpr
  constructor
  · linarith only [H.1,Q,A,z.light_hue p b hb,p.bounds.left,p.ep]
  linarith only [H.2,Q,B,z.light_coord p b hb j,p.bounds.right,p.ep]

end Encoding


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Encoding.fourier
#print axioms L128.PetersenStability.Encoding.noise
#print axioms L128.PetersenStability.Encoding.heavy_coord
#print axioms L128.PetersenStability.Encoding.light_hue

