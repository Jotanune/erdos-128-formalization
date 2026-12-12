import Rigidity_HexagonBandMass
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Hexagon
open Minimum PathStructure DegreeReduction ColourWalk
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {E : I→I→Prop} [DecidableRel E]

structure FourBands (E : I→I→Prop) [DecidableRel E] (φ : I→Fin 9) (w : V I) (d : Fin 3) : Prop where
  colours : ∀ x : CoreNode φ,x.1=paint d (band E φ x)
  edges : ∀ x y : CoreNode φ,E x.2.val y.2.val ↔ levelAdj (band E φ x) (band E φ y)
  small : ∀ x : CoreNode φ,band E φ x<4
  ends : (∃ x : CoreNode φ,band E φ x=0) ∧ (∃ x : CoreNode φ,band E φ x=3)
  price : ∀ j,j≠d → ∀ u : Fibre φ (core j),missMass E φ w j u.val=push φ w (core j)/2

theorem two_band_structure (sy : Symmetric E) (tf : TriangleFree E) {t : Fin 6→I} {φ : I→Fin 9}
    (m : Classes E t φ) (w : V I) (law : capacities w) (pos : ∀ i,0<w i) (reg : ∀ i,row (matrixOf E) w i=1/3)
    (high : ∀ U : Finset I,Independent E U → value w U≤1/3)
    (maxi : ∀ x y,x≠y → ¬E x y → ∃ z,E x z ∧ E y z)
    (z : ∀ k,Fibre φ (core k)) (d : Fin 3) (off : ¬RealEdge E φ d)
    (act₁ : RealEdge E φ (d+1)) (act₂ : RealEdge E φ (d+2)) : FourBands E φ w d := by
  classical
  have short:=tiny_paths sy tf m w law pos reg high z d off act₁ act₂
  obtain ⟨c,col,edges⟩:=layout sy m maxi short ⟨d,z d⟩
  let p:=push (band E φ) (nodeMass φ w)
  let b (i : Fin 3):=push φ w (core i)
  choose r const facts using (fun k=>local_prices sy tf m w pos reg high k (z k))
  have bpos (i : Fin 3) : 0<b i := by
    change 0<push φ w (core i);rw [←fibre_total]
    exact (pos (z i).val).trans_le (single_le_sum (f:=fun a : Fibre φ (core i)=>w a.val) (fun u _=>law.1 _) (mem_univ (z i)))
  have live:=band_live (band E φ) (nodeMass φ w) (fun x=>pos x.2.val)
  have nonneg (i) : 0≤p i:=Finset.sum_nonneg fun x _=>by split_ifs <;> first | exact law.1 _ | rfl
  have charge i (hi : 0<p i) : ColourWalk.degree p i=(b (c+0)+b (c+1)+b (c+2))-2*b (c+paint 0 i)+r (c+paint 0 i) := by
    obtain ⟨x,hi⟩:=(live i).mp hi
    have e : x.1=c+paint 0 i := by rw [col x,hi];simp [paint]
    rw [←hi,band_degree m w edges,core_degree m w law reg high,const]
    rw [hi,←e,add_zero,cyclic_mass]
  have two : ∃ k : Fin 3,r (c+k)=0 ∧ b (c+(k+1))/2≤r (c+(k+1)) ∧ b (c+(k+2))/2≤r (c+(k+2)) := by
    have rot : ∀ c d : Fin 3,∃ k,c+k=d ∧ c+(k+1)=d+1 ∧ c+(k+2)=d+2 := by decide
    obtain ⟨k,h,a,e⟩:=rot c d
    exact ⟨k,h ▸ (facts d).2.2.2 off,a ▸ (facts _).2.2.1 act₁,e ▸ (facts _).2.2.1 act₂⟩
  obtain ⟨r₀,r₁,r₂,_,_,p₀,_,_,p₃,p₄,p₅⟩:=four_levels p (fun j=>b (c+j)) (fun j=>r (c+j))
    (fun j=>bpos _) nonneg (band_prefix w pos short) (band_population w c col) charge two
  simp only [add_zero] at r₀ p₀ p₃
  have atd : c=d := by
    rcases (by decide : ∀ i d : Fin 3,i=d ∨ i=d+1 ∨ i=d+2) c d with h|h|h
    · exact h
    · rw [h] at r₀;have lim:=(facts _).2.2.1 act₁;change b (d+1)/2≤_ at lim;linarith only [r₀,lim,bpos (d+1)]
    · rw [h] at r₀;have lim:=(facts _).2.2.1 act₂;change b (d+2)/2≤_ at lim;linarith only [r₀,lim,bpos (d+2)]
  subst c
  refine ⟨col,edges,?_,⟨(live 0).mp (by change 0<p 0;rw [p₀];exact half_pos (bpos d)),
    (live 3).mp (by change 0<p 3;rw [p₃];exact half_pos (bpos d))⟩,?_⟩
  · intro x
    have h:=(live (band E φ x)).mpr ⟨x,rfl⟩
    change 0<p (band E φ x) at h
    rcases (by decide : ∀ i : Fin 6,i<4 ∨ i=4 ∨ i=5) (band E φ x) with lt|eq|eq
    · exact lt
    · rw [eq,p₄] at h;exact False.elim (lt_irrefl _ h)
    · rw [eq,p₅] at h;exact False.elim (lt_irrefl _ h)
  · intro j ne u;rw [const]
    rcases (by decide : ∀ j d : Fin 3,j≠d → j=d+1 ∨ j=d+2) j d ne with h|h
    · exact h ▸ r₁
    · exact h ▸ r₂
end
end SparseHalfSuite.Graphon.Hexagon
#print axioms SparseHalfSuite.Graphon.Hexagon.two_band_structure
