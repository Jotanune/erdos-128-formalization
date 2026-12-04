import Main_ForestArchivedDegreeTerminal
open SparseHalfSuite.Cuts
open SparseHalfSuite.Cuts.DirectPanels SparseHalfSuite.Cuts.DirectPanels.DegreeTape
namespace SparseHalfSuite.JointLeaf011006
def region : OuterRecord:=⟨(687143/1638400),(17179/40960),(121/256),(243/512),(3197/75200),(2/47),(491/1024),(123/256)⟩
def bills : PanelParameters:=⟨⟨(221413656199/1099511627776),(110727755535/549755813888),(21737050365/68719476736),0,0,(4532619383547/781250000000000),(2367176569/274877906944),(84689328811/1099511627776),(522919671/2147483648),(267736710513/1099511627776),(638377766421/1099511627776),(461145269863/1099511627776),(64319561315/549755813888),0,(12628096721691783/100000000000000000),(67674711953/1099511627776)⟩,(110914740175/549755813888),(27748032949/137438953472),(264376261/549755813888),(19079781677/137438953472),(137085668597/274877906944),(491/1024),(46743865345/1099511627776),(3367254359939/137438953472000)⟩
def left : Multipliers:=⟨(4261577/1000000),(977/500000),(2051/500000),(4741/500000),0⟩
def right : Multipliers:=⟨(8474959/1000000),(121119/1000000),(-3957/125000),(52733/125000),0⟩
def smallPrice : List Slab:=[
  ⟨(3301/23781),.low,.endpoint .capacity,.endpoint .capacity⟩,
  ⟨(132057/951257),.crossing,.endpoint .capacity,.endpoint .capacity⟩,
  ⟨(2072123360891/11310921358500),.high,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(1758078609191/9048737086800),.high,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(1548715441391/7540614239000),.high,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(1506842807831/7238989669440),.high,.endpoint .capacity,.endpoint .capacity⟩,
  ⟨(25281346664647/120649827824000),.high,.endpoint .capacity,.endpoint .capacity⟩,
  ⟨(19086484899083/90487370868000),.high,.mixed (-20141221/274877906944) (92870933/68719476736) (-1158088521/1099511627776),.mixed (-20141221/274877906944) (92870933/68719476736) (-1611259791/1099511627776)⟩,
  ⟨(9794192250737/45243685434000),.high,.endpoint .flip,.endpoint .flip⟩,
  ⟨(1287011481641/5655460679250),.high,.endpoint .flip,.endpoint .flip⟩,
  ⟨(940288/2972625),.high,.endpoint .flip,.endpoint .flip⟩]
def bias : List Slab:=[
  ⟨(3301/95124),.low,.endpoint .one,.endpoint .capacity⟩,
  ⟨(3301/47562),.low,.endpoint .capacity,.endpoint .tail⟩,
  ⟨(3301/23781),.low,.endpoint .capacity,.endpoint .tail⟩,
  ⟨(132057/951257),.crossing,.endpoint .capacity,.endpoint .tail⟩,
  ⟨(2072123360891/11310921358500),.high,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(1548715441391/7540614239000),.high,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(19086484899083/90487370868000),.high,.endpoint .capacity,.endpoint .tail⟩,
  ⟨(9794192250737/45243685434000),.high,.mixed (-6096183431/549755813888) (4792665/1099511627776) (-106822343/274877906944),.endpoint .tail⟩,
  ⟨(1287011481641/5655460679250),.high,.endpoint .flip,.endpoint .tail⟩,
  ⟨(940288/2972625),.high,.endpoint .flip,.endpoint .tail⟩]
theorem checked : archivedTerminal .ordinary region bills left right false smallPrice bias 12=true:=by native_decide
theorem terminal {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop) : JointBox (T:ℝ) region.box:=
  archived_terminal_sound .ordinary region bills left right false smallPrice bias 12 checked lo hi
end SparseHalfSuite.JointLeaf011006
#print axioms SparseHalfSuite.JointLeaf011006.checked
#print axioms SparseHalfSuite.JointLeaf011006.terminal
