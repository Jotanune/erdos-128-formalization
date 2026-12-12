import PetersenStability.Debits

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


namespace Encoding

variable {c : Centers G X Y x} (z : Encoding c ε) (p : Near G w X Y ε x y)


theorem dominant : ∃b,0≤z.charge b := by
  rcases le_total (z.hue false) (z.hue true) with h|h
  · exact ⟨true,sub_nonneg.mpr h⟩
  exact ⟨false,sub_nonneg.mpr h⟩

include p

theorem cluster_sum (b : Bool) (u : V) : ∑j,z.cluster b j u≤X u := by
  have K : (∑j, ind (z.slice b j) u*X u)≤X u := by
    by_cases h : ∃j,u∈z.slice b j
    · obtain ⟨j,hj⟩:=h
      exact (z.one_mark b u (fun _=>X u) j hj).le
    push_neg at h
    exact (z.no_mark b u (fun _=>X u) h).trans_le (p.d.left u)
  simpa only [ind,ite_mul,one_mul,zero_mul,cluster,restricted] using K

theorem proposal_nn (b : Bool) (a : Name) (u : V) : 0≤z.proposal b a u := by
  rcases a with j|a
  · exact set_nn p.d.left _ _
  exact c.weight_nn p _ _

theorem proposal_sub (b : Bool) (u : V) : cover (z.proposal b) u≤w u := by
  unfold cover
  rw [label_sum b]
  simp only [z.proposal_x,z.proposal_y]
  linarith only [c.partition p u,set_nn p.d.right c.rest u,z.cluster_sum p b u,p.d.join u]

theorem proposal_size (b : Bool) (hb : 0≤z.charge b) (a : Name) :
    |load (z.proposal b a)-1/10|≤14000000*ε := by
  rcases labels b a with ⟨j,rfl⟩|⟨t,rfl⟩
  · rw [z.proposal_x,z.load_cluster]
    exact z.heavy_coord p b hb j
  rw [z.proposal_y,load,c.weight_mass]
  linarith only [p.ep,c.each_error p t]

theorem proposal_unfilled (b : Bool) (hb : 0≤z.charge b) :
    unfilled (z.proposal b) ≤17000000*ε := by
  have E (a : Angle) : load (c.weight a)=c.mass a := c.weight_mass a
  unfold unfilled
  rw [label_sum b]
  simp only [z.proposal_x,z.proposal_y,z.load_cluster,E]
  change 1-(z.hue b+∑a,c.mass a)≤_
  linarith only [p.xy,z.hues p b,z.light_hue p b hb,c.covered p,c.residual_mass p,p.ep]

include z in
theorem seed : Nonempty (Seed G w) := by
  obtain ⟨b,hb⟩:=z.dominant
  refine ⟨z.proposal b,z.proposal_nn p b,z.proposal_sub p b,?_,?_,?_⟩
  · intro a
    linarith only [z.proposal_size p b hb a,p.et]
  · linarith only [z.proposal_debt p b,p.et]
  linarith only [z.proposal_unfilled p b hb,z.proposal_debt p b,p.et]

end Encoding

/-- Recover ten classes from the two scalar inequalities. The proof
    starts with an actual minimum cut and keeps the original weights. -/
theorem recognize (tf : TriangleFree G) (hw : Normalized w)
    (hc : cut G w≤3/100+η) (hb : 1/50-η≤ beta G w) :
    Nonempty (Seed G w) := by
  obtain ⟨X,Y,x,y,p⟩:=near tf hw (show 0≤η by norm_num [η]) le_rfl hc hb
  obtain ⟨c⟩:=p.centers
  obtain ⟨z⟩:=c.codes p
  exact z.seed p


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Encoding.proposal_unfilled
#print axioms L128.PetersenStability.Encoding.seed
#print axioms L128.PetersenStability.recognize

