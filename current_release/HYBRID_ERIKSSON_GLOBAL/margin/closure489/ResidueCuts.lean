import RootMean
import PrintedBCL
import Main_SiteMoments
open Finset R3Spectral
namespace SparseHalfSuite.Cuts
open GlobalDensityBridge
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

theorem local_minimum_prices (A:M I) (tr:R4Sphere.TF A) (w:V I) (hw:capacities w)
    (pa:R4Rounding.LargeCut (2/47)) (bc:PrintedBCL) :
    let z:=2*energy A w
    ∃ (S:Finset I), (∀ Z,insideCost A w S ≤ insideCost A w Z) ∧
      insideCost A w S≤2/47 ∧ insideCost A w S≤z/4 ∧
      insideCost A w S≤z/2-(∑ v,w v*(row A w v)^2) ∧
      insideCost A w S≤z/2-z^2 ∧
      ((z≤1243/5000 ∨ 3197/10000≤z) → insideCost A w S≤1/25) := by
  intro z
  obtain ⟨S,mini,m0,_⟩:=minimum_from_unweighted A tr hw pa
  let i:=insideCost A w S
  let d:=row A w
  let p:CheapCutTwoRoots.Law I:=⟨w,hw.1,hw.2⟩
  have g : (∑ v,w v*d v)=z := by dsimp [z,energy,R4Rounding.cost,form,d];ring
  have bh: R4Rounding.HasSplit A (z/4) w := by
    refine ⟨fun v=>(1/2)*w v,fun v=>⟨by linarith only [hw.1 v],by linarith only [hw.1 v]⟩,?_⟩
    have comp: (fun v=>w v-(1/2)*w v)=(fun v=>(1/2)*w v) := by funext v;ring
    change energy A (fun v=>(1/2)*w v)+energy A (fun v=>w v-(1/2)*w v)≤z/4
    rw [comp];change R4Rounding.cost A _ + R4Rounding.cost A _ ≤ _
    rw [R4Rounding.costScale];change _≤(2*R4Rounding.cost A w)/4;ring_nf; rfl
  obtain ⟨U,_,up,_⟩:=minimum_from_split A tr hw bh
  have one (v:I) : i≤energy A w-neighborField A w d v := by
    let N:=univ.filter fun z=>A v z=1
    have n:shore w N=neighborMass A w v := by
      funext a;rcases tr.entries v a with k|k <;> simp [N,shore,neighborMass,k]
    have rem:shore w Nᶜ=(fun a=>w a-neighborMass A w v a) := by
      funext a;have h:=congrFun (shore_decomposition w N) a
      rw [n] at h;linarith
    have raw:=mini N
    unfold insideCost at raw
    rw [n,rem,neighbor_zero A tr w v,(residual_energy A tr w v).1,zero_add] at raw
    exact raw
  have sum0:=p.mono one
  change p.E (fun _=>i)≤p.E (fun v=>energy A w-neighborField A w d v) at sum0
  rw [p.const,p.sub,p.const] at sum0
  have field:=neighbor_expectation A tr.symmetry w d
  change (∑ v,w v*neighborField A w d v) = ∑ v,w v*d v*d v at field
  have sq: (∑ v,w v*d v*d v)=∑ v,w v*(d v)^2 := by apply sum_congr rfl;intro v _;ring
  change i≤energy A w-(∑ v,w v*neighborField A w d v) at sum0
  rw [field,sq] at sum0
  have jensen:=p.sq_mean d
  change (∑ v,w v*d v)^2≤(∑ v,w v*d v^2) at jensen
  rw [g] at jensen
  refine ⟨S,mini,m0,(mini U).trans up,?_,?_,?_⟩
  · change i≤(2*energy A w)/2-_;linarith only [sum0]
  · change i≤(2*energy A w)/2-z^2;linarith only [sum0,jensen]
  · intro outside
    rcases outside with low|high
    · obtain ⟨Z,h⟩:=low_closed_from_printed bc A tr w hw (by change 2*energy A w≤1243/5000 at low; linarith only [low])
      exact (mini Z).trans h
    · have hp:=upper_from_printed bc
      rcases high.lt_or_eq with e|e
      · obtain ⟨Z,_,h,_⟩:=minimum_from_split A tr hw (real_density_cut A tr _ isOpen_Ioi hp w hw e)
        exact (mini Z).trans h
      · obtain ⟨Z,h⟩:=endpoint_high A tr _ hp w hw (by norm_num) (by norm_num) e.symm
        exact (mini Z).trans h

end
end SparseHalfSuite.Cuts
#print axioms SparseHalfSuite.Cuts.local_minimum_prices

