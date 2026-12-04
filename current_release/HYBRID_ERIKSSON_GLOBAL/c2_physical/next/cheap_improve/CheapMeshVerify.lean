import CheapMeshCost
namespace CheapDiscount.Mesh
open Iv

structure cert where
  gamma : ℚ
  varHi : ℚ
  normHi : ℚ
  etaHi : ℚ
  missHi : ℚ
  edgeHi : ℚ
  projHi : ℚ
  biasHi : ℚ
  traceLo : ℚ
  deriving Repr

def cert.check (c:cert) (b:Box) : Prop :=
  b.small ∧ 0<b.p.l ∧ 0<b.r.l ∧ 0<c.gamma ∧ c.gamma≤1 ∧ b.validQuad c.gamma ∧
  (b.r.times b.sigma).h≤c.gamma*c.varHi ∧ 0≤c.etaHi ∧ 0≤b.r.l-b.q.h ∧
  c.varHi≤4*c.etaHi*(c.etaHi+b.r.l-b.q.h) ∧ 0≤c.normHi ∧ c.normHi≤1 ∧
  c.varHi≤(b.r.l^2+c.varHi)*c.normHi^2 ∧
  (b.defBudget c.normHi c.etaHi).h≤c.missHi ∧
  (c.missHi≤c.edgeHi ∨ b.r.h*c.missHi≤c.edgeHi ∧ c.varHi≤2*(c.edgeHi-b.r.h*c.missHi) ∧
     c.varHi*c.edgeHi≤(c.edgeHi-b.r.h*c.missHi)^2) ∧
  (c.normHi≤c.biasHi ∨ 0≤c.biasHi ∧ 4/27≤c.projHi ∧ c.varHi/b.r.l^2≤2*(c.projHi-4/27) ∧
    c.varHi/b.r.l^2*c.projHi≤(c.projHi-4/27)^2 ∧ c.varHi*c.projHi≤(b.r.l*c.biasHi)^2) ∧
  (c.traceLo≤0 ∨ c.traceLo≤2*b.r.l-12*c.edgeHi/b.r.l) ∧
  (b.cutBudget c.missHi c.biasHi c.traceLo).h<IQ-b.loss.h
instance (c:cert) (b:Box):Decidable (c.check b):=by unfold cert.check;infer_instance

def Box.closed (b:Box) : Prop:=∀ m:Model,b.x.has m.x → b.f.has m.f → False
theorem Box.certified (b:Box) (c:cert) (h:c.check b) : b.closed := by
  intro m x f
  obtain ⟨sm,pp,rp,gp,g1,quad,vh,ep,order,ehi,up,u1,uhi,dh,eh,bh,sh,price⟩:=h
  have loc:=locate m b sm x f
  have v:=variance_cert m b loc c.gamma c.varHi gp g1 quad vh
  have η:=local_shortfall m b loc v ep order ehi
  have means:=local_means m b loc v up u1 rp.le uhi
  have d: m.D≤(c.missHi:ℝ):=(local_deficit m b loc means.1 η sm.1 pp).trans (by exact_mod_cast dh)
  exact final_price m b loc d (local_spectral m b loc v means.2 rp bh)
    (local_trace m b loc (local_edge m b loc v d rp.le eh) rp sh) rp price
theorem Box.empty (b:Box) (no:b.rawPhi.h<0) : b.closed:=by
  intro m x _
  have low:0≤ph m:=m.letPh
  have up:=rawPhi_has m b x
  have n:(b.rawPhi.h:ℝ)<0:=by exact_mod_cast no
  linarith only [low,up.2,n]
theorem Box.splitX (b:Box) (v:ℚ) (left:(Box.mk ⟨b.x.l,v⟩ b.f).closed)
    (right:(Box.mk ⟨v,b.x.h⟩ b.f).closed) : b.closed:=by
  intro m x f
  rcases le_total m.x (v:ℝ) with l|r
  · exact left m ⟨x.1,l⟩ f
  · exact right m ⟨r,x.2⟩ f
theorem Box.splitF (b:Box) (v:ℚ) (left:(Box.mk b.x ⟨b.f.l,v⟩).closed)
    (right:(Box.mk b.x ⟨v,b.f.h⟩).closed) : b.closed:=by
  intro m x f
  rcases le_total m.f (v:ℝ) with l|r
  · exact left m x ⟨f.1,l⟩
  · exact right m x ⟨r,f.2⟩
end CheapDiscount.Mesh
#print axioms CheapDiscount.Mesh.Box.certified
