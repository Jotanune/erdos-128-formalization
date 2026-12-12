import ThirdPermutation
open Finset R3Spectral
namespace SparseHalfSuite.Graphon.Third.Census
open Minimum PathStructure DegreeReduction
variable {E : Rel₁₂} {p n m d : ℕ}


/-- Membership mask of the candidate four-subsets. Only the inclusion
of all actual four-subsets is needed for soundness. -/
def fourMask : ℕ := 9019518416950528558373478086511232658977980824891177721177636926312346534904278502866076317039886743974800348292372143905644807215480958775237835488942453051668846182647161161037274733495616198149652297823688715717490612562306141359265081465565467854673342699403354940986817845874764633529205803336231917398034701497470041669715694603746520683890897369439285370071567381344193454993657249195117220471000791645913668473717009001933967755774593934979111054344231577961265519786509424914993787525969883891775230937249580508937411303737085216831792849129536857440755810684386765932932522726498704062926851676801191109397721563337290469546593159306783723490656974674389093123101979104082196530366139935153676787433316011952451486612663142615937474023795516992075400134893200204727844995998951625883097717194480925354219710827004991988362796457207541259889284928480274903134055283027556557847166618239008918497945729456755850136110877182754890514963209391382876402222025697174614501916945810118310632911594641236439309996245705637523280183078958843675536246168687862230052141975967592561709435272113064816116797257869623324140692840999239078360718209389913210880

def complete : Bool :=
  (List.range 12).all fun d =>
    (List.range d).all fun c =>
      (List.range c).all fun b =>
        (List.range b).all fun a => fourMask.testBit (Palette.label a b c d)
set_option maxHeartbeats 1000000 in
theorem complete_check : complete = true := by decide +kernel

theorem actual (S : Pattern12) (h : S.card=4) :
    ∃ m, Palette.coded S m ∧ fourMask.testBit m = true := by
  let f := S.orderEmbOfFin h
  have up (i j : Fin 4) (ij : i<j) : (f i).val ∈ List.range (f j).val :=
    List.mem_range.mpr (f.strictMono ij)
  have one := List.all_eq_true.mp complete_check (f 3).val (List.mem_range.mpr (f 3).isLt)
  have two := List.all_eq_true.mp one (f 2).val (up 2 3 (by decide))
  have three := List.all_eq_true.mp two (f 1).val (up 1 2 (by decide))
  exact ⟨_,Palette.label_four S h,List.all_eq_true.mp three (f 0).val (up 0 1 (by decide))⟩

theorem outside {S : Pattern12} (h : Palette.coded S m) {i : ℕ} (big : 12≤ i) :
    m.testBit i = false := by
  apply Bool.eq_false_iff.mpr
  intro hi
  obtain ⟨j,_,hj⟩:=(h i).mp hi
  exact (not_lt.mpr big) (hj ▸ j.isLt)

theorem restrict {S : Pattern12} (h : Palette.coded S m) (r : V₁₂) :
    m.testBit r = true ↔ r∈S := by
  rw [h r.val]
  exact ⟨fun ⟨j,hj,e⟩=>Fin.ext e ▸ hj,fun hr=>⟨r,hr,rfl⟩⟩

theorem block_word [DecidableRel E] (sy : Symmetric E) (ir : Irreflexive E)
    (r : V₁₂) (front : Prefix E p r.val) (v : Palette.coded (univ.filter (E r)) m) :
    ∃ x, x<2^(11-r.val) ∧ m=row p r ||| (x <<< (r.val+1)) ∧
        ∀ j : V₁₂,r.val<j.val → (x.testBit (j.val-(r.val+1))=true ↔ E r j) := by
  let x := (m >>> (r.val+1)) % 2^(11-r.val)
  have ex (i : ℕ) (ri : r.val< i) (i12 : i<12) :
      x.testBit (i-(r.val+1)) = m.testBit i := by
    have low : i-(r.val+1)<11-r.val := by omega
    simp only [x,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,low,decide_true,Bool.true_and,
      show r.val+1+(i-(r.val+1))=i by omega]
  have info (j : V₁₂) : m.testBit j = true ↔ E r j := by
    simp only [restrict v j,mem_filter,mem_univ,true_and]
  refine ⟨x,Nat.mod_lt _ (by positivity),?_,fun j h=>?_⟩
  · apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases small : i<12
    · let j : V₁₂:=⟨i,small⟩
      have atRow : (row p r).testBit i = true ↔ i<r.val ∧ E j r := by
        simpa only [Fin.lt_def,j,and_self_left] using (front j r)
      apply Bool.eq_iff_iff.mpr
      rw [info j,Bool.or_eq_true,atRow,Bool.and_eq_true,decide_eq_true_eq]
      rcases lt_trichotomy i r.val with lt|eq|gt
      · exact ⟨fun e=>Or.inl ⟨lt,sy e⟩,by rintro (⟨_,e⟩|⟨bad,_⟩); exact sy e; omega⟩
      · have ej : j=r:=Fin.ext eq
        simp [eq,ej,ir r]
      · rw [ex i gt small,info j]
        simp [show ¬i<r.val by omega,show i≥r.val+1 by omega]
    · have off : m.testBit i=false := outside v (by omega)
      have big : ¬ i-(r.val+1)<11-r.val := by omega
      simp only [off,row,x,Nat.testBit_mod_two_pow,big,small,decide_false,Bool.false_and,
        Bool.and_false,Bool.or_false]
  · rw [ex _ h j.isLt,info]

end SparseHalfSuite.Graphon.Third.Census
#print axioms SparseHalfSuite.Graphon.Third.Census.complete_check
#print axioms SparseHalfSuite.Graphon.Third.Census.actual
#print axioms SparseHalfSuite.Graphon.Third.Census.outside
#print axioms SparseHalfSuite.Graphon.Third.Census.restrict
#print axioms SparseHalfSuite.Graphon.Third.Census.block_word
