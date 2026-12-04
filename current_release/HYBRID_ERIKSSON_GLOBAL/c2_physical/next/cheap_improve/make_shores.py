import os
for v in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[v]="1"
from pathlib import Path
import re
here=Path(__file__).parent
raw=(here/"../../../margin/closure489/PhysicalCheapSites.lean").read_text(encoding="utf-8-sig")
prefix=raw[:raw.index("theorem physical_cheap_sites")].replace("import RootGeometry","import CheapGeometry2397\nimport CompletedAnchor\nimport VarianceAndTail").replace("open Minimum PathStructure DegreeReduction Deletion","open Minimum PathStructure DegreeReduction Deletion CheapDiscount")
middle=raw[raw.index("  intro A x"):raw.index("  have law0:=")]
middle=re.sub(r"\bT\b","tPrice",middle)
head="""theorem physical_discount_shores (E : I→I→Prop) [DecidableRel E] (sy : Symmetric E)
    (ir : Irreflexive E) (tf : TriangleFree E) {w : V I}
    (hw : capacities w) (S : Finset I) (smaller : value w S ≤ 1/2)
    (cap : insideCost (matrixOf E) w S ≤ 1/25) (bad : tPrice ≤ beta (matrixOf E) w) :
    let A:=matrixOf E
    let x:=value w S
    let y:=1-x
    let k:=1/2-x
    let X:=shore w S
    let j:=energy A (shore w Sᶜ)
    let i:=insideCost A w S
    let Φ:=3/125-tPrice-(x-2/5)^2*(x/2+3/20)
    let loss:=1/25+x*k/2-tPrice-j
    ∃ (p q:Law I) (f:ℝ),
      (∀ v,X v=x*p.w v) ∧ (∀ v,shore w Sᶜ v=y*q.w v) ∧
      39/100≤x ∧ x≤41/100 ∧ 0≤Φ ∧ 0≤loss ∧ 1/25-loss ≤ i ∧
      0≤f ∧ f≤1 ∧ loss*x=f*Φ ∧
      let μ:=energy A q.w
      let r:=2*μ
      let t:=1-1/(2*y)
      let s:=(μ-tPrice/y^2)/t
      y^2*μ=j ∧ 4*tPrice≤μ ∧ μ≤203/2000 ∧ E2 q A=r ∧
      (s-r)*(y^2*k)=(1-f)*Φ ∧
      (∀ γ:ℝ, γ≤1 → (∀ v,degrees q A v≤t →
        0≤4*tPrice*(1-degrees q A v)^2-μ+s*degrees q A v+(1-γ)*(degrees q A v-r)^2) →
        γ*q.E (fun v=>(degrees q A v-r)^2)≤r*(s-r)) ∧
      (∀ v,let n:=neighborMass A q.w v
           let d:=∑ h,n h
           let a:=1/(2*y)
           let c:=((tPrice-energy A X)/y^2)/t
           c*d+max 0 (t-d)/a*(c-form A q.w X/y-μ+a*4*tPrice*(1-d))≤form A n X/y) := by
"""
middle=middle.replace("  intro A x\n","  intro A x y k X j i Φ loss\n").replace("  let X:=shore w S\n","").replace("  let y:=1-x\n","").replace("  let j:=energy A Y\n","").replace("  let i:=insideCost A w S\n","")
tail="""  let t:=1-1/(2*y)
  let s:=(μ-tPrice/y^2)/t
  have tpay:t*y=1/2-x := by dsimp [t,y];field_simp;ring
  have tp:0<t := by apply pos_of_mul_pos_left (b:=y) _ yp.le;rw [tpay];linarith
  have gap:=low_gap (M:=(203/2000:ℝ)) (by norm_num [tPrice]:0≤tPrice) budget (by norm_num [tPrice]) (1/10000000) (by norm_num [tPrice])
  have law0:=pure_moment_guard A tr X q.w x0 law big (by norm_num [tPrice]) eqm viol (by linarith only [gap])
  change 0≤(μ*(1-2*t)-tPrice/y^2)/t at law0
  have algebra:(s-2*μ)*(y^2*(1/2-x))=x*j-tPrice*y := by
    rw [←normalized,←tpay];dsimp only [s];field_simp [tp.ne',yp.ne']
    dsimp [t,y];field_simp;ring
  have s0:0≤s-2*μ := by
    have eq1:s-2*μ=(μ*(1-2*t)-tPrice/y^2)/t := by dsimp [s];field_simp;ring
    rwa [eq1]
  have keep:j+tPrice≤i+cutEnvelope x := by change j+tPrice≤(u+j)+_;linarith only [bad,restore]
  obtain ⟨lx,hx,ph,loss0,ix,f,f0,f1,frac,rem⟩:=geometry_fraction lower upper cap keep algebra s0
  have rd v:degrees q A v=row A q.w v := by
    apply sum_congr rfl;intro z _;ring
  have den:E2 q A=2*μ := by
    change (∑ v,q.w v*degrees q A v)=2*μ
    simp only [rd,μ,energy,R4Rounding.cost,form];ring
  have mu0:4*tPrice≤μ := by
    apply le_of_mul_le_mul_left (a:=y^2) _ (sq_pos_of_pos yp)
    nlinarith only [normalized,prop]
  refine ⟨p,q,f,xw,yw,lx,hx,ph,loss0,ix,f0,f1,frac,normalized,mu0,budget,den,rem,?_,?_⟩
  · intro γ γ1 guard
    let e:=neighborField A q.w (row A q.w)
    apply variance_bound q (degrees q A) e den _ γ1 _ _ guard
    · have eq:=neighbor_expectation A tr.symmetry q.w (row A q.w)
      change (∑ v,q.w v*e v)=∑ v,q.w v*degrees q A v^2
      rw [show (∑ v,q.w v*e v)=∑ v,q.w v*row A q.w v*row A q.w v from eq]
      apply sum_congr rfl;intro v _;rw [rd];ring
    · intro v le
      rw [rd] at le ⊢
      exact ((physical_site A tr X q.w x0 law big eqm viol v).1 le).1
    · intro v lt
      rw [rd] at lt ⊢
      have pay:=((physical_site A tr X q.w x0 law big eqm viol v).2 lt.le).1
      change e v≤row A q.w v*(μ-4*tPrice*(1/(2*y))^2)/t at pay
      have id2:4*tPrice*(1/(2*y))^2=tPrice/y^2 := by field_simp;ring
      rw [id2] at pay
      rw [mul_div_assoc,mul_comm] at pay;exact pay
  · intro v;exact physical_completed_anchor A tr X q.w x0 law big eqm viol v
end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.physical_discount_shores
"""
(here/"CheapPhysicalShore2397.lean").write_text((prefix+head+middle+tail).replace("tPrice≤i","tPrice ≤ i"),encoding="utf-8")


