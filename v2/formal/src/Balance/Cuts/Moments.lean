import Balance.Cuts.Mark
import Verify.Split
import Erdos128.OriginalMoment

/- Integer tests on four independent positions. The symmetric pair
carries both orders, so its physical mean is twice the interaction. -/
namespace L128.Balance.Cuts
open Erdos128 Flags
open scoped Classical
set_option maxHeartbeats 650000

def pair (i x y : ℕ) (e : Bool) : ℤ :=
  if e then bit i x*bit 0 y+bit 0 x*bit i y else 0
def entry (i x y z t : ℕ) (e : Bool) : ℤ :=
  6 * (pair i x y e*(gap i z*bit 0 t)) + pair 0 x y e*(gap i z*gap i t)
def cut (x y z t : ℕ) (e : Bool) : ℤ :=
  entry 1 x y z t e + entry 2 x y z t e + entry 3 x y z t e - bit 0 z*bit 0 t

noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V → ℝ} {a b c : V}

theorem one_mean (hw : Normalized w) (F : V → ℝ) :
    lawMean (iid w 1) (fun x => F (x 0))=lawMean w F := by
  rw [peel (n:=0)]
  simp only [Fin.cons_zero,lawMean_const (normalized_iid hw _)]

theorem two_mean (hw : Normalized w) (F : V → V → ℝ) :
    lawMean (iid w 2) (fun x => F (x 0) (x 1))=lawMean w (fun x => lawMean w (F x)) := by
  rw [peel (n:=1)]
  change lawMean w (fun a => lawMean (iid w 1) (fun x => F a (x 0)))=_
  simp only [one_mean hw]

theorem pair_mean (hw : Normalized w) (G : SimpleGraph V) (f : V → ℕ) (i : ℕ) :
    lawMean (iid w 2) (fun x =>
      (pair i (f (x 0)) (f (x 1)) (decide (G.Adj (x 0) (x 1))):ℝ))=
      2*interaction G (part w f i) (part w f 0) := by
  rw [two_mean hw (fun x y => (pair i (f x) (f y) (decide (G.Adj x y)):ℝ)),interaction]
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
  unfold lawMean
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases e : G.Adj x y <;> simp [e,pair,part]
  ring

theorem product_mean (hw : Normalized w) (u v : V → ℝ) :
    lawMean (iid w 2) (fun x => u (x 0)*v (x 1))=lawMean w u*lawMean w v := by
  rw [two_mean hw (fun x y => u x*v y)]
  simp only [lawMean_smul]
  simp only [lawMean,← Finset.sum_mul,← mul_assoc]

theorem gap_mean (hw : Normalized w) (f : V → ℕ) (i : ℕ) :
    lawMean w (fun x => (gap i (f x):ℝ))=slack (part w f i) := by
  simp only [gap,Int.cast_sub,Int.cast_one,Int.cast_mul,Int.cast_ofNat,
    lawMean_sub,lawMean_const hw,lawMean_smul,slack]
  rfl

theorem quadruple (hw : Normalized w) (u : V → V → ℝ) (v q : V → ℝ) :
    lawMean (iid w 4) (fun x => u (x 0) (x 1)*(v (x 2)*q (x 3)))=
      lawMean (iid w 2) (fun x => u (x 0) (x 1))*(lawMean w v*lawMean w q) := by
  rw [← product_mean hw]
  exact Flags.disjoint (a:=2) (b:=2) w (fun x => u (x 0) (x 1)) (fun x => v (x 0)*q (x 1))

theorem column_mean (hw : Normalized w) (G : SimpleGraph V) (f : V → ℕ) (i : ℕ) :
    lawMean (iid w 4) (fun x => (entry i (f (x 0)) (f (x 1)) (f (x 2)) (f (x 3))
      (decide (G.Adj (x 0) (x 1))):ℝ))=contribution G (part w f i) (part w f 0) := by
  let u := fun j x y => (pair j (f x) (f y) (decide (G.Adj x y)):ℝ)
  let v := fun x => (gap i (f x):ℝ)
  let q := fun x => (bit 0 (f x):ℝ)
  have he : interaction G (part w f 0) (part w f 0)=2*energy G (part w f 0) := by
    rw [interaction_eq_degree_sum,weighted_degree_average]
  simp only [entry,Int.cast_add,Int.cast_mul,Int.cast_ofNat,lawMean_add,lawMean_smul]
  rw [quadruple hw (u i) v q,quadruple hw (u 0) v v]
  have hq : lawMean w q=mass (part w f 0) := rfl
  simp only [u,v,pair_mean hw,gap_mean hw,hq,he,contribution]
  ring

theorem cut_mean (hw : Normalized w) (G : SimpleGraph V) (f : V → ℕ) :
    lawMean (iid w 4) (fun x => (cut (f (x 0)) (f (x 1)) (f (x 2)) (f (x 3))
      (decide (G.Adj (x 0) (x 1))):ℝ))=
    contribution G (part w f 1) (part w f 0)+contribution G (part w f 2) (part w f 0)+
      contribution G (part w f 3) (part w f 0)-mass (part w f 0)*mass (part w f 0) := by
  simp only [cut,Int.cast_sub,Int.cast_add,Int.cast_mul,lawMean_sub,lawMean_add,column_mean hw]
  have he := quadruple hw (fun _ _ => 1) (fun x => (bit 0 (f x):ℝ)) (fun x => (bit 0 (f x):ℝ))
  simp only [one_mul,lawMean_const (normalized_iid hw _)] at he
  rw [he]
  rfl

end
end L128.Balance.Cuts
#print axioms L128.Balance.Cuts.cut_mean

