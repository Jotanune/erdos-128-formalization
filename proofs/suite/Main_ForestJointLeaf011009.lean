import Main_ForestArchivedDegreeTerminal
open SparseHalfSuite.Cuts
open SparseHalfSuite.Cuts.DirectPanels SparseHalfSuite.Cuts.DirectPanels.DegreeTape
namespace SparseHalfSuite.JointLeaf011009
def region : OuterRecord:=⟨(687143/1638400),(17179/40960),(121/256),(61/128),(3197/75200),(2/47),(245/512),(491/1024)⟩
def bills : PanelParameters:=⟨⟨(221413656199/1099511627776),(110739985019/549755813888),(21737050365/68719476736),0,0,(241270002326189/40000000000000000),(2367176569/274877906944),(84689328811/1099511627776),(522919671/2147483648),(267736710513/1099511627776),(638377766421/1099511627776),(461145269863/1099511627776),(64188830499/549755813888),0,(12845134304450327/100000000000000000),(33706625161/549755813888)⟩,(110914740175/549755813888),(222072367003/1099511627776),(592396965/1099511627776),(19079781677/137438953472),(34257820551/68719476736),(245/512),(46743865345/1099511627776),(3367254359939/137438953472000)⟩
def left : Multipliers:=⟨(4140613/1000000),(401/200000),(3593/1000000),(9551/1000000),0⟩
def right : Multipliers:=⟨(331249/40000),(6049/50000),(-34807/1000000),(42191/100000),0⟩
def smallPrice : List Slab:=[
  ⟨(3301/23781),.low,.endpoint .capacity,.endpoint .capacity⟩,
  ⟨(132057/951257),.crossing,.endpoint .capacity,.endpoint .capacity⟩,
  ⟨(2072123360891/11310921358500),.high,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(1758078609191/9048737086800),.high,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(1548715441391/7540614239000),.high,.endpoint .lowerHalf,.endpoint .tail⟩,
  ⟨(1506842807831/7238989669440),.high,.endpoint .capacity,.endpoint .capacity⟩,
  ⟨(25281346664647/120649827824000),.high,.endpoint .capacity,.endpoint .capacity⟩,
  ⟨(19086484899083/90487370868000),.high,.mixed (-2349291/549755813888) (793130099/549755813888) (-1118374029/1099511627776),.mixed (-2349291/549755813888) (793130099/549755813888) (-1583373209/1099511627776)⟩,
  ⟨(76847839198723/361949483472000),.high,.mixed (-1529343523/1099511627776) (30807629/549755813888) (-510477265/1099511627776),.mixed (-1529343523/1099511627776) (30807629/549755813888) (-489266679/549755813888)⟩,
  ⟨(12891623133519/60324913912000),.high,.endpoint .flip,.endpoint .flip⟩,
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
  ⟨(9794192250737/45243685434000),.high,.mixed (-12141789327/1099511627776) (6921275/137438953472) (-143772803/549755813888),.endpoint .tail⟩,
  ⟨(1287011481641/5655460679250),.high,.endpoint .flip,.endpoint .tail⟩,
  ⟨(940288/2972625),.high,.endpoint .flip,.endpoint .tail⟩]
theorem checked : archivedTerminal .ordinary region bills left right false smallPrice bias 32=true:=by native_decide
theorem terminal {T : ℚ} (lo : bandBottom≤T) (hi : T≤bandTop) : JointBox (T:ℝ) region.box:=
  archived_terminal_sound .ordinary region bills left right false smallPrice bias 32 checked lo hi
end SparseHalfSuite.JointLeaf011009
#print axioms SparseHalfSuite.JointLeaf011009.checked
#print axioms SparseHalfSuite.JointLeaf011009.terminal
