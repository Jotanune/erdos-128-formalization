import PetersenStability.Residue

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


theorem both (f : Angle → ℝ) :
    (∑ a,f a) = (∑ i,f (plus i))+(∑ i,f (flip (plus i))) := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,plus,flip,Bool.not_false,sum_add_distrib]
  ring

theorem flip_sum (f : Angle → ℝ) : ∑ a,f (flip a)=∑ a,f a := by
  rw [both,both f]
  simp only [flip_flip,add_comm]

theorem angle_total (a : ℝ) : ∑ _ : Angle,a=6*a := by
  rw [sum_const,card_univ,nsmul_eq_mul]
  norm_num [Angle,Fintype.card_prod]

theorem sum_aggr {ι : Type*} [Fintype ι] (f : ι → V → ℝ) (g : V → ℝ) :
    ∑ i,av (f i) g = av (fun u=>∑ i,f i u) g := by
  simp only [av,sum_mul]
  rw [sum_comm]

theorem av_add_left (X Y f : V → ℝ) : av (fun v=>X v+Y v) f=av X f+av Y f := by
  simp only [av,add_mul,sum_add_distrib]

namespace Centers

variable (c : Centers G X Y x) (p : Near G w X Y ε x y)


include p

theorem weight_nn (a : Angle) : ∀u,0≤c.weight a u := set_nn p.d.right _

theorem partition (v : V) :
    (∑ a,c.weight a v)+restricted Y c.rest v=Y v := by
  by_cases h : v∈c.rest
  · have hh (a : Angle) (_ : a∈(univ : Finset Angle)) : c.weight a v=0 :=
      if_neg (h a)
    rw [sum_eq_zero hh,zero_add]
    exact if_pos h
  have E : ∃a,v∈c.zone a := by
    by_contra! e
    exact h e
  obtain ⟨a,ha⟩:=E
  rw [sum_eq_single a]
  · simp [weight,restricted,ha,h]
  · intro b _ ne
    exact if_neg (show v∉c.zone b from fun hb=>ne (c.unique p hb ha))
  · simp

theorem split (f : V → ℝ) :
    (∑ a,av (c.weight a) f)+av (restricted Y c.rest) f=av Y f := by
  rw [sum_aggr,←av_add_left]
  simp only [c.partition p]

theorem charge {f : V → ℝ} (hf : ∀v,0≤f v) :
    (∑ a,av (c.weight a) f)≤av Y f := by
  rw [←c.split p f]
  exact le_add_of_nonneg_right (av_nn (set_nn p.d.right _) hf)

theorem covered : (∑ a,c.mass a)+vol Y c.rest=y := by
  have h:=c.split p (fun _=>1)
  simp only [av_const (c.weight_mass _),av_const (vol_eq Y c.rest),av_const p.d.second,
    mul_one] at h
  exact h

theorem plus_charge {f : V → ℝ} (hf : ∀v,0≤f v) :
    (∑ i,av (c.weight (plus i)) f)≤av Y f := by
  have h:=c.charge p hf
  rw [both] at h
  exact (le_add_of_nonneg_right (sum_nonneg fun i _=>av_nn (c.weight_nn p (flip (plus i))) hf)).trans h

end Centers


end
end L128.PetersenStability
#print axioms L128.PetersenStability.both
#print axioms L128.PetersenStability.flip_sum
#print axioms L128.PetersenStability.Centers.covered
#print axioms L128.PetersenStability.Centers.charge
#print axioms L128.PetersenStability.Centers.plus_charge

