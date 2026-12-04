import Main_ForestArchivedDegreeTerminal
open SparseHalfSuite.Cuts
open SparseHalfSuite.Cuts.DirectPanels SparseHalfSuite.Cuts.DirectPanels.DegreeTape
namespace SparseHalfSuite.JointLeaf032069
def region : OuterRecord:=⟨(684763/1638400),(34239/81920),(129/256),(65/128),(1/25),(2/47),(31/64),(249/512)⟩
def bills : PanelParameters:=⟨⟨(13877096655/68719476736),(222101664731/1099511627776),(346924800893/1099511627776),0,0,(259478804787521/50000000000000000),(4588363265/549755813888),(42198002345/549755813888),(267475080409/1099511627776),(267476952515/1099511627776),(79996869673/137438953472),(114887019725/274877906944),(32515317279/274877906944),0,(477688542484489/4000000000000000),(34002397091/549755813888)⟩,(223472021415/1099511627776),(111858907059/549755813888),(404037347/274877906944),(77500686689/549755813888),(136404239351/274877906944),(31/64),(5711958073/137438953472),(3367254359939/137438953472000)⟩
def left : Multipliers:=⟨(583211/250000),(3213/1000000),(381/62500),(8339/500000),0⟩
def right : Multipliers:=⟨(5345959/1000000),(120901/1000000),(-1507/100000),(108557/250000),0⟩
def smallPrice : List Slab:=[
  ⟨(6721/381448),.low,.endpoint .capacity,.endpoint .capacity⟩,
  ⟨(114257/6103168),.low,.endpoint .capacity,.endpoint .capacity⟩,
  ⟨(60489/3051584),.low,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(33605/1525792),.low,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(20163/762896),.low,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(6721/190724),.low,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(6721/95362),.low,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(6721/47681),.low,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(134437/953637),.crossing,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(1399056942929/7578394299500),.high,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(9386467187861/45470365797000),.high,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(6588353302003/30313577198000),.high,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(159112604778359/727525852752000),.high,.mixed (-24018321/274877906944) (183930843/137438953472) (-17165223/17179869184),.mixed (-24018321/274877906944) (183930843/137438953472) (-1871195625/1099511627776)⟩,
  ⟨(80052365154323/363762926376000),.high,.endpoint .flip,.endpoint .flip⟩,
  ⟨(8104449068461/36376292637600),.high,.endpoint .flip,.endpoint .flip⟩,
  ⟨(2594648179537/11367591449250),.high,.endpoint .flip,.endpoint .flip⟩,
  ⟨(21749310966583/90940731594000),.high,.endpoint .flip,.endpoint .flip⟩,
  ⟨(758047883229/3031357719800),.high,.endpoint .flip,.endpoint .flip⟩,
  ⟨(6181421889361/22735182898500),.high,.endpoint .flip,.endpoint .flip⟩,
  ⟨(1880576/5960125),.high,.endpoint .flip,.endpoint .flip⟩]
def bias : List Slab:=[
  ⟨(6721/381448),.low,.endpoint .capacity,.endpoint .capacity⟩,
  ⟨(114257/6103168),.low,.endpoint .capacity,.endpoint .capacity⟩,
  ⟨(60489/3051584),.low,.endpoint .capacity,.endpoint .tail⟩,
  ⟨(33605/1525792),.low,.endpoint .capacity,.endpoint .tail⟩,
  ⟨(20163/762896),.low,.endpoint .capacity,.endpoint .tail⟩,
  ⟨(6721/190724),.low,.endpoint .capacity,.endpoint .tail⟩,
  ⟨(6721/95362),.low,.endpoint .capacity,.endpoint .tail⟩,
  ⟨(6721/47681),.low,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(134437/953637),.crossing,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(1399056942929/7578394299500),.high,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(9386467187861/45470365797000),.high,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(38537994281731/181881463188000),.high,.endpoint .capacity,.endpoint .tail⟩,
  ⟨(78068114093749/363762926376000),.high,.endpoint .capacity,.endpoint .tail⟩,
  ⟨(6588353302003/30313577198000),.high,.mixed (-124252681/274877906944) (2750298193/549755813888) (-5030742655/1099511627776),.endpoint .tail⟩,
  ⟨(2594648179537/11367591449250),.high,.endpoint .flip,.endpoint .tail⟩,
  ⟨(1880576/5960125),.high,.endpoint .flip,.endpoint .tail⟩]
theorem checked : archivedTerminal .ordinary region bills left right true smallPrice bias 4=true:=by native_decide
theorem terminal {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop) : JointBox (T:ℝ) region.box:=
  archived_terminal_sound .ordinary region bills left right true smallPrice bias 4 checked lo hi
end SparseHalfSuite.JointLeaf032069
#print axioms SparseHalfSuite.JointLeaf032069.checked
#print axioms SparseHalfSuite.JointLeaf032069.terminal
