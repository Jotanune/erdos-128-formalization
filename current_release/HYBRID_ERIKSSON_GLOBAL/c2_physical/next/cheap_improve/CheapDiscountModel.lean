import CheapPhysicalShore2397
import AveragedAnchor
import ShoreBias
import BiasedPhysicalCut
open Finset CheapCutTwoRoots R3Spectral
namespace CheapDiscount
open SparseHalfSuite SparseHalfSuite.Cuts SparseHalfSuite.Minimum SparseHalfSuite.PathStructure SparseHalfSuite.DegreeReduction SparseHalfSuite.Deletion
noncomputable section

/-- Scalar consequences of the single physical cut, at the exact received price. -/
structure Model where
  x : ℝ
  f : ℝ
  i : ℝ
  μ : ℝ
  V : ℝ
  D : ℝ
  E : ℝ
  η : ℝ
  L : ℝ
  B : ℝ
  n : ℝ
  S : ℝ
  xl : 39/100≤x
  xh : x≤41/100
  fl : 0≤f
  fh : f≤1
  letPh : 0≤3/125-tPrice-(x-2/5)^2*(x/2+3/20)
  muLow : 4*tPrice≤μ
  muHigh : μ≤203/2000
  shore :
    let k:=1/2-x
    let y:=1-x
    let ph:=3/125-tPrice-(x-2/5)^2*(x/2+3/20)
    let loss:=f*ph/x
    y^2*μ=1/25+x*k/2-tPrice-loss ∧ 1/25-loss ≤ i
  var :
    let k:=1/2-x
    let y:=1-x
    let ph:=3/125-tPrice-(x-2/5)^2*(x/2+3/20)
    let σ:=(1-f)*ph/(y^2*k)
    let r:=2*μ
    let q:=k/y
    ∀ γ:ℝ, γ≤1 → (∀ v:ℝ,0≤v → v≤q →
      0≤4*tPrice*(1-v)^2-μ+(r+σ)*v+(1-γ)*(v-r)^2) → γ*V≤r*σ
  tail :
    let q:=(1/2-x)/(1-x)
    (2*η+2*μ-q)^2≤(2*μ-q)^2+V
  meanBias : ∀ a:ℝ, 0≤a → V≤((2*μ)^2+V)*a^2 → L≤(1+a)/2 ∧ B≤a
  ceiling :
    let k:=1/2-x
    let y:=1-x
    let q:=k/y
    let p:=1-q
    let ph:=3/125-tPrice-(x-2/5)^2*(x/2+3/20)
    let c:=1/2-(f*ph/x)/(x*k)
    D≤2*μ*(1-2*c)+2*η*max 0 (L-c+y/x*(μ-p*(4*tPrice)*(1-q)))/p
  V0 : 0≤V
  η0 : 0≤η
  D0 : 0≤D
  E0 : 0≤E
  Ele : E≤D
  covariance : (E-2*μ*D)^2≤V*E
  spectral1 : 0≤B → (2*μ*B)^2≤V*n
  spectral2 : 4/27≤n → (2*μ*(n-4/27))^2≤V*n
  n0 : 0≤n
  S0 : 0≤S
  traceFloor : 2*(2*μ)^2-12*E≤(2*μ)*S
  minCut : i≤x^2*(D/(2*μ))/2+(1-x)^2*D/2+x*(1-x)*(1+B-S)/4

variable {I : Type} [Fintype I] [DecidableEq I]
theorem oriented_model (E:I→I→Prop) [DecidableRel E] (sy:Symmetric E) (ir:Irreflexive E)
    (tf:TriangleFree E) {w:V I} (hw:capacities w) (Z:Finset I) (orient:value w Z≤1/2)
    (cheap:insideCost (matrixOf E) w Z≤1/25)
    (mi:∀ Z',insideCost (matrixOf E) w Z ≤ insideCost (matrixOf E) w Z')
    (bad:tPrice≤beta (matrixOf E) w) : Nonempty Model := by
  let A:=matrixOf E
  let X:=shore w Z
  let x:=value w Z
  let y:=1-x
  let k:=1/2-x
  let j:=energy A (shore w Zᶜ)
  let i:=insideCost A w Z
  let φ:=3/125-tPrice-(x-2/5)^2*(x/2+3/20)
  let loss:=1/25+x*k/2-tPrice-j
  obtain ⟨p,q,f,xw,yw,xlo,xhi,ph,l0,ilo,f0,f1,frac,pay,ml,mh,den,sid,vm,_⟩:=
    SparseHalfSuite.Cuts.physical_discount_shores E sy ir tf hw Z orient cheap bad
  let μ:=energy A q.w
  let r:=2*μ
  let t:=1-1/(2*y)
  let pp:=1/(2*y)
  let s:=(μ-tPrice/y^2)/t
  have xp:0<x := by change 39/100≤x at xlo;linarith
  have yp:1/2<y := by change x≤41/100 at xhi;dsimp [y];linarith
  have y0:0<y:=by linarith
  have kp:0<k:=by change x≤41/100 at xhi;dsimp [k];linarith
  have p0:0<pp:=by dsimp [pp];positivity
  have tpay:t*y=k:=by dsimp [t,k,y];field_simp;ring
  have tp:0<t:=pos_of_mul_pos_left (tpay ▸ kp) y0.le
  have te:t=k/y:=(eq_div_iff y0.ne').mpr tpay
  have zp:1-t=pp:=by dsimp [t,pp];ring
  have fe:loss=f*φ/x:=(eq_div_iff xp.ne').mpr frac
  have ye: y^2*μ=1/25+x*k/2-tPrice-f*φ/x:=by
    change y^2*μ=j at pay;rw [←fe,pay];dsimp [loss];ring
  have σe:s-r=(1-f)*φ/(y^2*k):=(eq_div_iff (mul_pos (sq_pos_of_pos y0) kp).ne').mpr sid
  have ms:1/25-f*φ/x ≤ i:=by rw [←fe];exact ilo
  have rp:0<r:=by change 4*tPrice≤μ at ml;dsimp [r];dsimp [tPrice] at ml;linarith
  have tr:=matrix_triangle E sy ir tf
  have tri b v z : A b v*A b z*A v z=0 := by
    have h:=tr.triangle b v z; rw [tr.symmetry z b] at h;nlinarith only [h]
  let d:=degrees q A
  have d0 v:0≤d v := q.nonneg (fun z=>by rcases tr.entries v z with h|h <;> norm_num [A,h])
  have d1 v:d v≤1 := (q.mono (g:=fun _=>1) (fun z=>by rcases tr.entries v z with h|h <;> norm_num [A,h])).trans_eq (q.const _)
  let τ:=biased q d r d0 rp den
  let F:=signF A
  let M:=forward p F (fun _=>1)
  let θ:=backward τ F M
  let N:=forward p F (fun b=>1-θ b)
  let n:=q.E (fun v=>N v^2)
  let B:=p.E (fun b=>q.E (F b)*(1-θ b))
  let V:=q.E (fun v=>(d v-r)^2)
  let g:=missing p q A
  let D:=p.E (defect q A)
  let Et:=q.E (fun v=>d v*g v)
  let η:=q.E (fun v=>max 0 (t-d v))
  let L:=q.E (coverage p A)
  let S:=τ.E (fun v=>q.E (fun z=>corr p.w F v z^2))
  have g0 v:0≤g v:=(missing_bounds p q A tr.entries tri v).1
  have gd v:g v≤d v:=(missing_bounds p q A tr.entries tri v).2
  have dg:q.E g=D:=missing_total p q A
  have v0:0≤V:=q.nonneg fun v=>sq_nonneg _
  have sg b v:|F b v|=1:=by rcases tr.entries b v with z|z <;> norm_num [F,signF,A,z]
  have np b:τ.E (F b)≤0:=by
    rw [show τ.E (F b)= -defect q A b/r from biased_sign q A tr.symmetry rp d0 den b]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (defect_positive q A tr.entries tri _)) rp.le
  have spec:=projection p q d rp d0 den F sg np
  let c:=1/2-(f*φ/x)/(x*k)
  let c₀:=((tPrice-energy A X)/y^2)/t*y/x
  have cc:c≤c₀:=by
    have cap':energy A X+j≤1/25:=cheap
    have c0:c₀*(x*k)=tPrice-energy A X:=by
      rw [←tpay];dsimp only [c₀];field_simp;ring
    apply le_of_mul_le_mul_right (a:=x*k) _ (mul_pos xp kp)
    rw [c0];dsimp only [c];rw [←fe]
    have h: (1/2-loss/(x*k))*(x*k)=x*k/2-loss:=by field_simp;ring
    rw [h];dsimp only [loss];linarith
  have xmass:∑ v,X v=1-y:=by change (∑ v,shore w Z v)=1-(1-value w Z);simp [shore,value]
  have split:(fun v=>X v+y*q.w v)=w := by rw [←shore_decomposition w Z];funext v;change _=X v+shore w Zᶜ v;rw [yw]
  have site:=anchor_normalize A tr.symmetry p q X xp yp xw tr xmass (split ▸ bad)
  have anchor:=anchored_average p q A tr.symmetry (r:=r) (t:=t) (h:=y/x) (K:=4*tPrice)
    (μ:=μ) (z:=pp) p0 (div_nonneg y0.le xp.le) (by norm_num [tPrice]) cc d0 den site
  have cut:=arbitrary_root_cut A w Z p q τ tr.symmetry tr.entries tri xp y0 xw yw mi
  rw [degree_bias_absolute p q A tr.symmetry tr.entries tri rp d0 den] at cut
  have mEq:M=(fun v=>p.E (fun b=>F b v)):=by funext v;dsimp [M,forward];simp only [mul_one]
  change i≤x^2*(D/r)/2+y^2*D/2+x*y*(1+p.E (fun b=>q.E (F b)*(1-backward τ F (fun v=>p.E (fun b=>F b v)) b))-S)/4 at cut
  rw [←mEq] at cut
  have eb:=weighted_defect_square q d g (r:=r) g0 gd
  change (Et-r*(q.E g))^2≤V*Et at eb;rw [dg] at eb
  have tail:=lower_shortfall q d (t:=t) den
  refine ⟨⟨x,f,i,μ,V,D,Et,η,L,B,n,S,
    xlo,xhi,f0,f1,ph,ml,mh,⟨ye,ms⟩,
    ?_,?_,?_,?_,v0,q.nonneg (fun _=>le_max_left _ _),
    p.nonneg (defect_positive q A tr.entries tri),q.nonneg (fun v=>mul_nonneg (d0 v) (g0 v)),
    ?_,eb,spec.1,spec.2,q.nonneg (fun _=>sq_nonneg _),
    τ.nonneg (fun _=>q.nonneg (fun _=>sq_nonneg _)),physical_trace p q A tr.symmetry tr.entries tri rp d0 den,cut⟩⟩
  · dsimp only
    intro γ γ1 guard
    have eq:r+(1-f)*φ/(y^2*k)=s:=by rw [←σe];ring
    change γ*V≤r*((1-f)*φ/(y^2*k))
    rw [←σe]
    apply vm γ γ1
    intro v hv
    apply (show 0≤4*tPrice*(1-d v)^2-μ+(r+(1-f)*φ/(y^2*k))*d v+(1-γ)*(d v-r)^2 from guard (d v) (d0 v) (te ▸ hv)) |> (fun h=>by rwa [eq] at h)
  · change (2*η+r-k/y)^2≤(r-k/y)^2+V
    rw [←te];exact tail
  · intro a a0 ub
    apply shore_bias_bounds p q τ A tr.entries a0
    intro b
    by_cases sm:q.E (F b)<0
    · exact sm.le.trans a0
    · have h:=sign_mean_bound q d (F b) rp d0 den (sg b) (np b) (le_of_not_gt sm)
      have mm:(q.E (F b))^2≤a^2:=le_of_mul_le_mul_left (h.trans ub) (by nlinarith only [sq_pos_of_pos rp,v0])
      by_contra! no
      nlinarith only [mm,mul_pos (sub_pos.mpr no) (show 0<q.E (F b)+a by linarith)]
  · change D≤r*(1-2*c)+2*η*max 0 (L-c+y/x*(μ-(1-k/y)*(4*tPrice)*(1-k/y)))/(1-k/y)
    rw [←te,zp];simpa only [zp] using anchor
  · rw [←dg];exact q.mono fun v=>mul_le_of_le_one_left (g0 v) (d1 v)
end
end CheapDiscount
#print axioms CheapDiscount.oriented_model


