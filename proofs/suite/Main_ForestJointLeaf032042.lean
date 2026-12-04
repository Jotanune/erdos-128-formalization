import Main_ForestArchivedDegreeTerminal
open SparseHalfSuite.Cuts
open SparseHalfSuite.Cuts.DirectPanels SparseHalfSuite.Cuts.DirectPanels.DegreeTape
namespace SparseHalfSuite.JointLeaf032042
def region : OuterRecord:=⟨(342373/819200),(684763/1638400),(65/128),(131/256),(1/25),(2/47),(31/64),(249/512)⟩
def bills : PanelParameters:=⟨⟨(222085828115/1099511627776),(55538493499/274877906944),(346918616441/1099511627776),0,0,(1048494653287473/200000000000000000),(4583264549/549755813888),(42196954759/549755813888),(267473208067/1099511627776),(133737540205/549755813888),(639986365891/1099511627776),(459536670393/1099511627776),(130052987639/1099511627776),0,(1195714063331481/10000000000000000),(34002397091/549755813888)⟩,(111826633737/549755813888),(55974787843/274877906944),(1745177377/1099511627776),(38754552595/274877906944),(545303429873/1099511627776),(31/64),(45703946061/1099511627776),(3367254359939/137438953472000)⟩
def left : Multipliers:=⟨(2328889/1000000),(3179/1000000),(7087/1000000),(211/12500),0⟩
def right : Multipliers:=⟨(5339831/1000000),(2999/25000),(-14911/1000000),(86873/200000),0⟩
def smallPrice : List Slab:=[
  ⟨(134437/7629096),.low,.endpoint .capacity,.endpoint .capacity⟩,
  ⟨(2285429/122065536),.low,.endpoint .capacity,.endpoint .capacity⟩,
  ⟨(403311/20344256),.low,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(672185/30516384),.low,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(134437/5086064),.low,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(134437/3814548),.low,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(134437/1907274),.low,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(134437/953637),.low,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(67227/476827),.crossing,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(8395099244333/45471986979900),.high,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(6258094091033/30314657986600),.high,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(39532648330631/181887947919600),.high,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(106081756809827/485034527785600),.high,.endpoint .one,.endpoint .one⟩,
  ⟨(160114677106957/727551791678400),.high,.mixed (-331874371/274877906944) (14991895/68719476736) (-588489767/1099511627776),.mixed (-331874371/274877906944) (14991895/68719476736) (-678861097/549755813888)⟩,
  ⟨(5403292029713/24251726389280),.high,.endpoint .flip,.endpoint .flip⟩,
  ⟨(5189591514383/22735993489950),.high,.endpoint .flip,.endpoint .flip⟩,
  ⟨(14500271966499/60629315973200),.high,.endpoint .flip,.endpoint .flip⟩,
  ⟨(4548489968393/18188794791960),.high,.endpoint .flip,.endpoint .flip⟩,
  ⟨(4121088937733/15157328993300),.high,.endpoint .flip,.endpoint .flip⟩,
  ⟨(7522304/23840925),.high,.endpoint .flip,.endpoint .flip⟩]
def bias : List Slab:=[
  ⟨(134437/7629096),.low,.endpoint .capacity,.endpoint .capacity⟩,
  ⟨(2285429/122065536),.low,.endpoint .capacity,.endpoint .capacity⟩,
  ⟨(403311/20344256),.low,.endpoint .capacity,.endpoint .tail⟩,
  ⟨(672185/30516384),.low,.endpoint .capacity,.endpoint .tail⟩,
  ⟨(134437/5086064),.low,.endpoint .capacity,.endpoint .tail⟩,
  ⟨(134437/3814548),.low,.endpoint .capacity,.endpoint .tail⟩,
  ⟨(134437/1907274),.low,.endpoint .capacity,.endpoint .tail⟩,
  ⟨(134437/953637),.low,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(67227/476827),.crossing,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(8395099244333/45471986979900),.high,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(6258094091033/30314657986600),.high,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(77081212876829/363775895839200),.high,.endpoint .capacity,.endpoint .tail⟩,
  ⟨(52048836512697/242517263892800),.high,.endpoint .capacity,.endpoint .tail⟩,
  ⟨(39532648330631/181887947919600),.high,.mixed (-44988483/137438953472) (5636979827/1099511627776) (-5087815283/1099511627776),.endpoint .tail⟩,
  ⟨(5189591514383/22735993489950),.high,.endpoint .flip,.endpoint .tail⟩,
  ⟨(7522304/23840925),.high,.endpoint .flip,.endpoint .tail⟩]
theorem checked : archivedTerminal .ordinary region bills left right true smallPrice bias 4=true:=by native_decide
theorem terminal {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop) : JointBox (T:ℝ) region.box:=
  archived_terminal_sound .ordinary region bills left right true smallPrice bias 4 checked lo hi
end SparseHalfSuite.JointLeaf032042
#print axioms SparseHalfSuite.JointLeaf032042.checked
#print axioms SparseHalfSuite.JointLeaf032042.terminal
