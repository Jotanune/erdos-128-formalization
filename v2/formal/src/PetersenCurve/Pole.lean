import PetersenCurve.Correlation

/- Equality forces a finite collection of pairs of opposite columns.
   In each pair the whole cross-interface is present. -/
namespace L128.PetersenCurve
open Erdos128 L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ} {r : ℝ}

variable {i u v z : V}

structure Pole (G : SimpleGraph V) (Y : V → ℝ) where
  a : V
  b : V
  pos : 0<Y a
  neg : 0<Y b
  e : G.Adj a b

def Pole.swap (A : Pole G Y) : Pole G Y := ⟨A.b,A.a,A.neg,A.pos,G.symm A.e⟩
def Pole.contains (A : Pole G Y) (z : V) := G.Adj A.a z ∨ G.Adj A.b z
def Pole.mass (A : Pole G Y) (z : V) := pair G A.a A.b z
def EquivCol (G : SimpleGraph V) (X : V → ℝ) (u z : V) :=
  ∀ i,0<X i → bit G i u=bit G i z
def OppCol (G : SimpleGraph V) (X : V → ℝ) (u z : V) :=
  ∀ i,0<X i → bit G i u= -bit G i z

omit [Fintype V] in
theorem OppCol.symm (e : OppCol G X u z) : OppCol G X z u := by
  intro i hi
  rw [e i hi,neg_neg]

theorem dot_swap (h : OppCol G X u v) (z : V) (hx : ∀ i,0≤X i) :
    dot G X u z = -dot G X v z := by
  unfold dot
  rw [←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rcases (hx i).eq_or_lt with he|hi
  · rw [←he,zero_mul,zero_mul,neg_zero]
  · rw [h i hi,neg_mul,mul_neg]

namespace Tight
variable (p : Tight G w X Y (2/5))
include p

theorem poles (hu : 0<Y u) : ∃ A : Pole G Y, A.a=u := by
  obtain ⟨v,hv,e⟩ := p.friend hu
  exact ⟨⟨u,v,hu,hv,e⟩,rfl⟩

theorem flip (A : Pole G Y) : OppCol G X A.a A.b :=
  fun _ hi => p.opposite hi A.pos A.neg A.e

theorem outside (A : Pole G Y) (hz : 0<Y z) (hn : ¬A.contains z) :
    dot G X A.a z=0 := by
  have t := zero_on_supp p.d.right (fun _ hu => p.residual A.pos A.neg A.e hu)
      ((p.tail A.pos A.neg).trans (by norm_num)) hz
  have h := not_or.mp hn
  simpa [pair,hit,h.1,h.2,sq_eq_zero_iff] using t

theorem linked (hu : 0<Y u) (hz : 0<Y z) : G.Adj u z ↔ OppCol G X u z := by
  refine ⟨fun h _ hi => p.opposite hi hu hz h,?_⟩
  intro h
  obtain ⟨A,rfl⟩ := p.poles hu
  have t : dot G X A.a z= -(2/5) :=
    (dot_swap h z p.d.left).trans (congrArg Neg.neg (p.dot_same (fun _ _ => rfl)))
  by_contra hn
  by_cases e : G.Adj A.b z
  · have hh : dot G X A.a z=2/5 := p.dot_same (fun _ hi => p.same A.pos A.neg hz A.e e hi)
    linarith only [t,hh]
  linarith only [t,p.outside A hz (not_or.mpr ⟨hn,e⟩)]

theorem positive_side (A : Pole G Y) (hz : 0<Y z) :
    G.Adj A.b z ↔ EquivCol G X A.a z := by
  refine ⟨fun e _ hi => p.same A.pos A.neg hz A.e e hi,fun h => ?_⟩
  apply (p.linked A.neg hz).mpr
  intro i hi
  rw [(p.flip A).symm i hi,h i hi]

theorem mass_of (A : Pole G Y) : ∑ z,Y z*A.mass z=1/5 := by
  simpa only [Pole.mass,show (2:ℝ)*(1/2-2/5)=1/5 by norm_num] using p.pair_mass A.pos A.neg

theorem occupied (A : Pole G Y) (h : A.contains z) : A.mass z=1 := by
  rcases h with h|h
  · have e := p.tf z A.a A.b (G.symm h) A.e
    simp [Pole.mass,pair,hit,h,e]
  · have e := p.tf z A.b A.a (G.symm h) (G.symm A.e)
    simp [Pole.mass,pair,hit,h,e]

theorem disjoint (A B : Pole G Y) (e : dot G X A.a B.a=0) (hz : 0<Y z)
    (ha : A.contains z) (hb : B.contains z) : False := by
  have two (M : Pole G Y) (hm : M.contains z) :
      ∃ s:ℝ, (s=1 ∨ s= -1) ∧ ∀ i, 0<X i → bit G i M.a=s*bit G i z := by
    rcases hm with hm|hm
    · exact ⟨-1,.inr rfl,fun _ hi => by rw [neg_one_mul,p.opposite hi M.pos hz hm]⟩
    exact ⟨1,.inl rfl,fun _ hi => by rw [one_mul,(p.positive_side M hz).mp hm _ hi]⟩
  obtain ⟨a,hs,f⟩ := two A ha
  obtain ⟨b,ht,g⟩ := two B hb
  have h : dot G X A.a B.a = 2/5*(a*b) := by
    refine (on_supp (g:=fun _ => a*b) p.d.left ?_).trans ?_
    · intro i hi
      rw [f i hi,g i hi,mul_mul_mul_comm,sign_sq,mul_one]
    rw [←sum_mul,p.d.first]
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl <;> norm_num [e] at h

end Tight
end
end L128.PetersenCurve
#print axioms L128.PetersenCurve.Tight.linked
#print axioms L128.PetersenCurve.Tight.disjoint

