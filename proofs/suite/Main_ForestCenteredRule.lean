import Main_ForestCenteredSlab
namespace SparseHalfSuite.Cuts.DirectPanels.DegreeTape
open Forest ForestArithmetic

theorem raw_rule_sound (rule : SlabRule) (m : Method (n:=6)) (w : Multipliers) (o : ForestObservable)
    (J H : ℚ) (b : OuterRecord) (fixed high : Bool) (p : Piece) {T : ℚ} (x z i L D d : ℝ)
    (lo hi : ℚ) (lower : bandBottom≤T) (upper : T≤bandTop) (right : 3/8≤x)
    (fit : InBox (coord4 x z i L) b.box) (inside : BoxContains (baseBox b) (entries b T x z i L))
    (bounds : 0≤lo ∧ 0<(baseBox b 4).lo ∧ 0<(baseBox b 12).lo) (hd : (lo:ℝ)≤d ∧ d≤(hi:ℝ))
    (split : p.eligible (baseBox b 3) lo hi=true) (ok : rawRule rule m w o J H b fixed high p lo hi=true) :
    let a:=cutAt T x z i L J H D
    let cap:=if fixed then (b.ih:ℝ) else i
    priceLower high d a.h≤priceUpper high d a.h ((3673/10000)/a.y) →
    ∃ z₀ z₁,max 0 (a.q-d)=z₀+z₁*d ∧ DegreeTests
      (degreeIntercept w.realRow o high a.r a.L (dualSlope a) (4*a.t) a.p (a.price cap) (a.slope cap)
        (allowance o w.realRow a) z₀ z₁)
      (tailQuadratic a.h (a.price cap) (a.slope cap) (4*a.t) z₀ z₁)
      (degreeSlope w.realRow o high a.r a.h) high d a.h ((3673/10000)/a.y):=by
  intro a cap span
  let box:=baseBox b
  let u:=rawPoint T x z i L (max 0 (a.q-d))
  let obs:=rawObs (currentCap b fixed)
  let tape:=rawBounds b lo hi
  let input:=obs.input w o J H (rawHinge p obs.q).1 (rawHinge p obs.q).2
  have within : BoxContains tape u:=raw_bounds b lower upper fit (inside 3) lo hi hd
  have lev : 3/128≤(T:ℝ):=by
    exact (by norm_num [bandBottom] : (3/128:ℝ)≤(bandBottom:ℝ)).trans (Rat.cast_le.mpr lower)
  have phy : TrueObservations obs u a cap:=by
    have r:=raw_observes (currentCap b fixed) (T:ℝ) x z i L J H D (max 0 (a.q-d)) right lev
    cases fixed <;> exact r
  refine ⟨(rawHinge p obs.q).1.eval u,(rawHinge p obs.q).2.eval u,
    raw_hinge p b obs.q _ _ _ _ _ _ _ _ _ hd (inside 3) split phy.2.2.2.1,?_⟩
  have yl : ((box 12).lo:ℝ)≤a.y:=(inside 12).1
  have α : (3673/10000:ℝ)/a.y≤(alphaHi box:ℝ):=by
    unfold alphaHi;push_cast
    apply div_le_div_of_nonneg_left (by norm_num) (Rat.cast_pos.mpr bounds.2.2) yl
  have rectangle:=price_rectangle high lo (box 4).lo (box 4).hi (alphaHi box) d a.h
    ((3673/10000)/a.y) bounds.1 bounds.2.1 hd.1 (inside 4).1 (inside 4).2 α
  cases rule with
  | endpoint e=>exact physical_choice m e w o high obs J H _ _ tape lo hi u within d hd a cap phy rfl rfl ok
  | vacant=>
    have empty:=of_decide_eq_true ok
    exfalso;exact (Rat.cast_lt.mpr empty).not_ge ((rectangle.1.trans span).trans rectangle.2)
  | mixed A B F=>
    have checked:=mixed_check_sound m (intercept w o high input) (slope w o high input)
      ((tail input).eval u) tape lo hi (leftPrice high lo (box 4).hi)
      (rightPrice high lo (box 4).lo (alphaHi box)) A B F u within high d a.h
      ((3673/10000)/a.y) hd rectangle.1 rectangle.2 ok
    obtain ⟨rr,LL,s,k,pp,t,C,U,h,_,zl,zu⟩:=observation_sound obs w o J H (rawHinge p obs.q).1 (rawHinge p obs.q).2 u a cap phy rfl rfl
    change DegreeTests ((intercept w o high (obs.input w o J H (rawHinge p obs.q).1 (rawHinge p obs.q).2)).eval u)
      ((tail (obs.input w o J H (rawHinge p obs.q).1 (rawHinge p obs.q).2)).eval u)
      ((slope w o high (obs.input w o J H (rawHinge p obs.q).1 (rawHinge p obs.q).2)).eval u) high d a.h _ at checked
    rw [intercept_eval,tail_eval,slope_eval,rr,LL,s,k,pp,t,C,U,h,zl,zu] at checked
    exact checked

end SparseHalfSuite.Cuts.DirectPanels.DegreeTape
#print axioms SparseHalfSuite.Cuts.DirectPanels.DegreeTape.raw_rule_sound
