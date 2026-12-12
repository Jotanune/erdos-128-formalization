import Selection.Basis

namespace L128.Selection
open Erdos128 L128.Universal L128.Universal.Fill
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {H : V → ℝ} {a M : ℝ}


open Finset
variable {c d c' : ℝ} {μ P Q : V→ℝ}

theorem mix_two (G : SimpleGraph V) (x y : ℝ) (hx : 0≤x) (hy : 0≤y) (eq : x+y=1)
    (hp : PhysicalPortion H a P) (hq : PhysicalPortion H a Q)
    (avg : ∀ v,x*P v+y*Q v=d*H v) :
    Model G H a d (x*energy G P+y*energy G Q) := by
  let π (b : Bool):=if b then x else y
  let F (b : Bool):=if b then P else Q
  apply finite_law π F
  · constructor
    · intro b
      cases b
      · exact hy
      · exact hx
    · simpa [π,Fintype.sum_bool,add_comm] using eq
  · intro b
    cases b
    · exact hq
    · exact hp
  · intro v
    simpa [F,π,lawMean,Fintype.sum_bool,add_comm] using avg v
  · simp [lawMean,Fintype.sum_bool,F,π,add_comm]

theorem affine (h : Model G H a d c) (mass : ∑ v,H v=M) (s t : ℝ)
    (hs : 0≤s) (hs' : s≤1) (ht : 0≤s+t) (ht' : s+t≤1) :
    Model G H (s*M+t*a) (s+t*d) ((s^2+2*s*t*d)*energy G H+t^2*c) := by
  obtain ⟨I,fi,π,F,hπ,hf,hm,he⟩:=h
  refine ⟨I,fi,π,fun i v=>s*H v+t*F i v,hπ,?_,?_,?_⟩
  · intro i
    refine ⟨fun v=>affine_range ((hf i).1 v).1 ((hf i).1 v).2 hs hs' ht ht',?_⟩
    rw [sum_add_distrib,←mul_sum,←mul_sum,mass,(hf i).2]
  · intro v
    rw [lawMean_add,lawMean_const hπ,lawMean_smul,hm]
    ring
  · have hi : lawMean π (fun i=>interaction G (fun v=>s*H v) (F i))=
        d*(s*(2*energy G H)) := by
      rw [mean_interaction]
      simp only [hm,interaction_scale]
      rw [interaction_symm,interaction_scale,interaction_self]
    simp only [energy_affine,lawMean_add,lawMean_const hπ,lawMean_smul,hi,energy_scale]
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg t)]

theorem thin_half (bcl : Partitions.{u}) (tf : TriangleFree G)
    (hn : ∀ v,0≤H v) (hm : ∑ v,H v=M) (hp : 0<M) (ha : 0≤a) (hm' : 2*a≤M) :
    Model G H a (a/M) (a^2/8) := by
  have t:=affine (half bcl tf hn hm hp) hm 0 (2*a/M) le_rfl (by norm_num)
    (by rw [zero_add];positivity) (by rwa [zero_add,div_le_one hp])
  rw [show 0*M+2*a/M*(M/2)=a from by field_simp,
    show 0+2*a/M*(1/2)=a/M from by field_simp; ring,
    show (0^2+2*0*(2*a/M)*(1/2))*energy G H+(2*a/M)^2*(M^2/32)=a^2/8 from
      by field_simp; ring] at t
  exact t

theorem complement (h : Model G H a d c) (hm : ∑ v,H v=M) :
    Model G H (M-a) (1-d) ((1-2*d)*energy G H+c) := by
  have t:=affine h hm 1 (-1) (by norm_num) le_rfl (by norm_num) (by norm_num)
  simpa only [mul_one,one_mul,one_pow,neg_one_mul,mul_neg,neg_mul,neg_sq,sub_eq_add_neg] using t

theorem combine (hp : PhysicalPortion H a P) (ha : 0<a) (hm : a<M)
    (hrest : ∀ v,P v+Q v=H v)
    (hr : Model G Q a (a/(M-a)) c) :
    Model G H a (a/M) ((a*energy G P+(M-a)*c)/M) := by
  obtain ⟨I,fi,π,F,hπ,hf,havg,hcost⟩:=hr
  have ho : 0<M:=ha.trans hm
  have hd:=sub_pos.mpr hm
  let σ : Option I→ℝ:=fun i=>Option.elim i (a/M) (fun j=>(M-a)/M*π j)
  let A : Option I→V→ℝ:=fun i=>Option.elim i P F
  have hσ : Normalized σ := by
    constructor
    · intro i
      cases i with
      | none=>exact div_nonneg ha.le ho.le
      | some j=>exact mul_nonneg (div_nonneg hd.le ho.le) (hπ.1 j)
    · rw [Fintype.sum_option]
      change a/M+∑ j,(M-a)/M*π j=1
      rw [←mul_sum,hπ.2]
      field_simp
  have mean (g : (V→ℝ)→ℝ) :
      lawMean σ (fun i=>g (A i))=
        a/M*g P+(M-a)/M*lawMean π (fun j=>g (F j)):=by
    unfold lawMean
    rw [Fintype.sum_option,mul_sum]
    simp only [σ,A,Option.elim,mul_assoc]
  refine ⟨Option I,inferInstance,σ,A,hσ,?_,?_,?_⟩
  · intro j
    cases j with
    | none=>exact hp
    | some i=>
      refine ⟨fun v=>⟨((hf i).1 v).1,?_⟩,(hf i).2⟩
      exact ((hf i).1 v).2.trans (by linarith only [hrest v,(hp.1 v).1])
  · intro v
    rw [mean (fun g=>g v),havg,←hrest v]
    field_simp; ring
  · rw [mean (energy G)]
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcost (div_nonneg hd.le ho.le))).trans
    apply le_of_eq
    ring

end
end L128.Selection
#print axioms L128.Selection.mix_two
#print axioms L128.Selection.affine
#print axioms L128.Selection.thin_half
#print axioms L128.Selection.complement
#print axioms L128.Selection.combine
