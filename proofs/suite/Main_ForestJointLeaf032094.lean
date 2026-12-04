import Main_ForestArchivedDegreeTerminal
open SparseHalfSuite.Cuts
open SparseHalfSuite.Cuts.DirectPanels SparseHalfSuite.Cuts.DirectPanels.DegreeTape
namespace SparseHalfSuite.JointLeaf032094
def region : OuterRecord:=⟨(684763/1638400),(34239/81920),(1/2),(129/256),(1/25),(2/47),(31/64),(249/512)⟩
def bills : PanelParameters:=⟨⟨(221982872443/1099511627776),(222050974715/1099511627776),(346924800893/1099511627776),0,0,(2568304064267487/500000000000000000),(4592655187/549755813888),(42198002345/549755813888),(267475080409/1099511627776),(267476952515/1099511627776),(79996869673/137438953472),(114887019725/274877906944),(4064682905/34359738368),0,(11927752631394587/100000000000000000),(34002397091/549755813888)⟩,(223292291741/1099511627776),(55884502059/274877906944),(743516761/549755813888),(77500686689/549755813888),(272965603641/549755813888),(31/64),(11421770185/274877906944),(3367254359939/137438953472000)⟩
def left : Multipliers:=⟨(23333/10000),(1623/500000),(5767/1000000),(8309/500000),0⟩
def right : Multipliers:=⟨(5348399/1000000),(12187/100000),(-4059/250000),(433939/1000000),0⟩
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
  ⟨(159112604778359/727525852752000),.high,.mixed (-212718019/1099511627776) (677393015/549755813888) (-262951795/274877906944),.mixed (-212718019/1099511627776) (677393015/549755813888) (-916181977/549755813888)⟩,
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
  ⟨(6588353302003/30313577198000),.high,.mixed (-814769585/1099511627776) (2591418763/549755813888) (-1225666801/274877906944),.endpoint .tail⟩,
  ⟨(2594648179537/11367591449250),.high,.endpoint .flip,.endpoint .tail⟩,
  ⟨(1880576/5960125),.high,.endpoint .flip,.endpoint .tail⟩]
theorem checked : archivedTerminal .ordinary region bills left right true smallPrice bias 4=true:=by native_decide
theorem terminal {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop) : JointBox (T:ℝ) region.box:=
  archived_terminal_sound .ordinary region bills left right true smallPrice bias 4 checked lo hi
end SparseHalfSuite.JointLeaf032094
#print axioms SparseHalfSuite.JointLeaf032094.checked
#print axioms SparseHalfSuite.JointLeaf032094.terminal
