import Coverage243
namespace HybridFiniteLift.Catalogue
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 200000
set_option maxHeartbeats 0

structure Pick (n : Nat) (src : Array Nat) (g : TFGraph (Fin n)) where
  index : Fin src.size
  perm : Equiv.Perm (Fin n)
  matched : ∀ a b, g.edge a b = raw n (src.getD index.val 0) (perm a) (perm b)

def stepPick {n : Nat} {src dst : Array Nat} (g : TFGraph (Fin (n+1)))
    (base : Pick n src (induced g Fin.castSucc)) (tables : Fin src.size → Array Nat)
    (valid : ∀ i, bankOK n (src.getD i.val 0) dst (tables i)) : Pick (n+1) dst g := by
  obtain ⟨i,p,hg⟩ := base
  let c := src.getD i.val 0
  have rawEq (a b : Fin n) : g.edge a.castSucc b.castSucc = raw n c (p a) (p b) := hg a b
  let sig := fun k : Fin n => g.edge (p.symm k).castSucc (Fin.last n)
  let s : Fin (2^n) := ⟨pack n sig, pack_lt n sig⟩
  have hsig (k : Fin n) : s.val.testBit k.val = g.edge (p.symm k).castSucc (Fin.last n) :=
    pack_bit n sig k
  have allowed : legal n c s.val := by
    intro a b ha hb
    have e := g.noTriangle (p.symm b).castSucc (Fin.last n) (p.symm a).castSucc
      ((hsig b).symm.trans hb) ((g.symm _ _).trans ((hsig a).symm.trans ha))
    simpa only [rawEq, Equiv.apply_symm_apply] using e
  have extended (a b : Fin (n+1)) : g.edge a b = extend n c s.val (lift p a) (lift p b) := by
    refine Fin.lastCases ?_ (fun u => ?_) a
    · refine Fin.lastCases ?_ (fun v => ?_) b
      · simp [extend, g.loopless]
      · simpa [extend, (p v).isLt, hsig] using g.symm (Fin.last n) v.castSucc
    · refine Fin.lastCases ?_ (fun v => ?_) b
      · simp [extend, (p u).isLt, hsig]
      · simpa [extend, (p u).isLt, (p v).isLt] using rawEq u v
  let program := tables i
  have hp := valid i
  let z := program.getD s.val 0
  have ok := hp s allowed
  have hz := ok.1
  have hl := ok.2.1
  have hr := ok.2.2.1
  have he := ok.2.2.2
  let q : Equiv.Perm (Fin (n+1)) :=
    ⟨mapAt n (direct z), mapAt n (inverse z), hl, hr⟩
  refine ⟨⟨target z,hz⟩,(lift p).trans q,fun a b => ?_⟩
  exact (extended a b).trans (he (lift p a) (lift p b))

def pick0 (g : TFGraph (Fin 0)) : Pick 0 hosts0 g :=
  ⟨⟨0,by decide⟩,Equiv.refl _,fun i => Fin.elim0 i⟩

def pick1 (g : TFGraph (Fin 1)) : Pick 1 hosts1 g :=
  stepPick g (pick0 (induced g Fin.castSucc)) (fun i => programs0.getD i.val #[]) (fun i => tables0 i)

def pick2 (g : TFGraph (Fin 2)) : Pick 2 hosts2 g :=
  stepPick g (pick1 (induced g Fin.castSucc)) (fun i => programs1.getD i.val #[]) (fun i => tables1 i)

def pick3 (g : TFGraph (Fin 3)) : Pick 3 hosts3 g :=
  stepPick g (pick2 (induced g Fin.castSucc)) (fun i => programs2.getD i.val #[]) (fun i => tables2 i)

def pick4 (g : TFGraph (Fin 4)) : Pick 4 hosts4 g :=
  stepPick g (pick3 (induced g Fin.castSucc)) (fun i => programs3.getD i.val #[]) (fun i => tables3 i)

def pick5 (g : TFGraph (Fin 5)) : Pick 5 hosts5 g :=
  stepPick g (pick4 (induced g Fin.castSucc)) (fun i => programs4.getD i.val #[]) (fun i => tables4 i)

def pick6 (g : TFGraph (Fin 6)) : Pick 6 hosts6 g :=
  stepPick g (pick5 (induced g Fin.castSucc)) (fun i => programs5.getD i.val #[]) (fun i => tables5 i)

def pick7 (g : TFGraph (Fin 7)) : Pick 7 hosts7 g :=
  stepPick g (pick6 (induced g Fin.castSucc)) (fun i => programs6.getD i.val #[]) (fun i => tables6 i)

def pick8 (g : TFGraph (Fin 8)) : Pick 8 hosts8 g :=
  stepPick g (pick7 (induced g Fin.castSucc)) (fun i => programs7.getD i.val #[]) (fun i => tables7 i)

def executableWitness (g : TFGraph Positions) : CatalogueWitness representative g :=
  let z := pick8 g
  ⟨⟨z.index.val,z.index.isLt⟩,z.perm,graph_ext z.matched⟩

def classify (g : TFGraph Positions) : Fin 410 := (executableWitness g).index

theorem finite_certificate_executable {V : Type*} [Fintype V] (w : V → ℝ)
    (hw : ∀ v, 0 ≤ w v) (one : ∑ v, w v = 1) (g : TFGraph V)
    (row : TFGraph Positions → ℝ)
    (priced : ∀ h, orbit8 row (representative h) = C243.price h) :
    expectation Positions w (fun x => row (induced g x)) < 0 :=
  C243.finite_certificate w hw one g representative executableWitness row priced

end HybridFiniteLift.Catalogue
#print axioms HybridFiniteLift.Catalogue.executableWitness
#print axioms HybridFiniteLift.Catalogue.finite_certificate_executable
