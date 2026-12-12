import PetersenStability.Tilt

namespace L128.PetersenStability
open Erdos128 L128.PetersenCurve L128.Bound23 L128.Universal.Fill L128.Selection Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 8192
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w X Y A Z : V → ℝ}
    {ε x y h T I B S e d q j : ℝ}


theorem both_box (g : Colour) (a b : Name) : 0≤ bothIn g a b∧bothIn g a b≤1 := by
  rw [both_true];split<;>norm_num

theorem part_nn (g : Colour) {u : Name → ℝ} (h : ∀a, 0≤u a) : 0≤part g u :=
  sum_nonneg fun a _=>mul_nonneg (unit_box _).1 (h a)

namespace Plan

variable (p : Plan G w)


theorem tilt_lower (z : Hand → ℝ) (hz : ∀q,level q=1 → 0≤z q∧z q≤1) :
    -(3/200)≤av p.tilt z := by
  have E (q : Hand) : -|p.tilt q|/2 ≤ p.tilt q*z q-p.tilt q/2 := by
    by_cases h : level q=1
    · have hq:=hz q h
      rcases le_total (p.tilt q) 0 with hn|hn
      · rw [abs_of_nonpos hn]
        linarith only [mul_le_mul_of_nonpos_left hq.2 hn]
      rw [abs_of_nonneg hn]
      linarith only [mul_nonneg hn hq.1]
    simp [p.tilt_large h]
  have F:=sum_le_sum (s:=univ) (fun q _=>E q)
  rw [←sum_div,sum_neg_distrib,sum_sub_distrib,←sum_div,p.tilt_zero] at F
  unfold av
  linarith only [F,p.tilt_abs]

theorem fees_le (s : Fin 5) (l : Bool) (z : Hand → ℝ)
    (hz : ∀q,level q=1 → 0≤z q∧z q≤1) :
    av (basePrice s l) z-3/200≤av (p.fees s l) z := by
  unfold fees
  rw [av_add_left]
  linarith only [p.tilt_lower z hz]

theorem edge_floor (s : Fin 5) (l : Bool) (a b : Name) (h : P.Adj a b) :
    1/12-3/200+lambda l*bothIn (away s) a b≤
      av (p.fees s l) (fun q=>bothIn (inside q) a b) := by
  have E:=p.fees_le s l (fun q=>bothIn (inside q) a b) (fun _ _=>both_box _ _ _)
  linarith only [E,law_edge s l a b h]

theorem toll_price (s : Fin 5) (l : Bool) (a : Name) :
    av (p.fees s l) (fun q=>(toll q a:ℝ))+lambda l*unit (away s a) =
      profit l+3/1000*p.skew a := by
  unfold fees
  rw [av_add_left,p.tilt_gain]
  linarith only [law_vertex s l a]

theorem total_gain (s : Fin 5) (l : Bool) :
    -p.leftOut*profit l+3/1000*(p.totalDiff-p.leftOut) ≤
      av (p.fees s l) (fun q=>av p.delta (fun a=>(toll q a:ℝ)))+
        lambda l*part (away s) p.delta := by
  rw [av_comm _ _ (fun q a=>(toll q a:ℝ))]
  have E : part (away s) p.delta=av p.delta (fun a=>unit (away s a)) :=
    sum_congr rfl fun _ _=>mul_comm _ _
  rw [E,←av_mul,←av_add]
  simp only [p.toll_price]
  rw [av_add,av_const p.deviations,av_mul]
  linarith only [p.skew_gain]

theorem paid_outside (s : Fin 5) (l b : Bool) (J : Bucket) (u : Name → ℝ)
    (hu : ∀a, 0≤u a ∧ u a≤1) (hs : ∀a,active J a=false → u a=0) :
    profit l+reward s l b J u-3/200 ≤
      av (p.fees s l) (gap u)+lambda l*part (colour s b) u := by
  have Z (q : Hand) (h : level q=1) : 0≤gap u q ∧ gap u q≤1 := by
    refine ⟨le_max_right _ _,max_le ?_ zero_le_one⟩
    rw [h,Nat.cast_one]
    exact sub_le_self _ (part_nn _ (fun a=>(hu a).1))
  linarith only [offshore s l b J u hu hs,p.fees_le s l (gap u) Z]

end Plan


end
end L128.PetersenStability
#print axioms L128.PetersenStability.Plan.edge_floor
#print axioms L128.PetersenStability.Plan.total_gain
#print axioms L128.PetersenStability.Plan.paid_outside

