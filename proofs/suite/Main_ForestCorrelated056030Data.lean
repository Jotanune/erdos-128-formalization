import Main_ForestCenteredTerminal
open SparseHalfSuite.Cuts SparseHalfSuite.Cuts.DirectPanels SparseHalfSuite.Cuts.DirectPanels.DegreeTape
namespace SparseHalfSuite.Correlated056030
def region : OuterRecord:=⟨(171297/409600),(342611/819200),(59/128),(15/32),(1/25),(2/47),(61/128),(123/256)⟩
def bills : PanelParameters:=⟨⟨(110715060411/549755813888),(110782711385/549755813888),(173542837029/549755813888),0,0,(5824750266193873/1000000000000000000),(9312367863/1099511627776),(42225239585/549755813888),(267521812011/1099511627776),(66881386037/274877906944),(79961218089/137438953472),(459844700079/1099511627776),(64268831895/549755813888),0,(3250054421339113/25000000000000000),(33786626557/549755813888)⟩,(1729924461/8589934592),(221919529109/1099511627776),(354106339/1099511627776),(77290126573/549755813888),(68567926841/137438953472),(61/128),(45607960619/1099511627776),(3367254359939/137438953472000)⟩
def left : Multipliers:=⟨(7466877/1000000),(307/250000),(1211/500000),(69/12500),0⟩
def right : Multipliers:=⟨(2986751/200000),(6333/50000),(-19063/500000),(206971/500000),0⟩
def left00 : Slab:=⟨(66989/476589),.low,.endpoint .capacity,.endpoint .capacity⟩
def left01 : Slab:=⟨(33503/238303),.crossing,.endpoint .capacity,.endpoint .capacity⟩
def left02 : Slab:=⟨(2093830900081/11357258846700),.high,.endpoint .lowerHalf,.endpoint .tail⟩
def left03 : Slab:=⟨(1774487674741/9085807077360),.high,.endpoint .lowerHalf,.endpoint .tail⟩
def left04 : Slab:=⟨(1561592191181/7571505897800),.high,.endpoint .lowerHalf,.endpoint .tail⟩
def left05 : Slab:=⟨(75453539950069/363432283094400),.high,.mixed (-379339331/549755813888) (424638539/549755813888) (-147618309/274877906944),.mixed (-379339331/549755813888) (424638539/549755813888) (-435396691/549755813888)⟩
def left06 : Slab:=⟨(116847161113/559126589376),.high,.endpoint .flip,.endpoint .flip⟩
def left07 : Slab:=⟨(19236221067553/90858070773600),.high,.endpoint .flip,.endpoint .flip⟩
def left08 : Slab:=⟨(9866667920467/45429035386800),.high,.endpoint .flip,.endpoint .flip⟩
def left09 : Slab:=⟨(1295472836731/5678629423350),.high,.endpoint .flip,.endpoint .flip⟩
def left10 : Slab:=⟨(3761152/11914725),.high,.endpoint .flip,.endpoint .flip⟩
def leftSlabs : List Slab:=[left00,left01,left02,left03,left04,left05,left06,left07,left08,left09,left10]
def right00 : Slab:=⟨(66989/953178),.low,.endpoint .one,.endpoint .capacity⟩
def right01 : Slab:=⟨(66989/476589),.low,.endpoint .capacity,.endpoint .tail⟩
def right02 : Slab:=⟨(33503/238303),.crossing,.endpoint .capacity,.endpoint .tail⟩
def right03 : Slab:=⟨(2093830900081/11357258846700),.high,.endpoint .capacity,.endpoint .tail⟩
def right04 : Slab:=⟨(1561592191181/7571505897800),.high,.endpoint .lowerHalf,.endpoint .tail⟩
def right05 : Slab:=⟨(116847161113/559126589376),.high,.mixed (-2210662077/549755813888) (797235125/549755813888) (-1100913485/549755813888),.endpoint .tail⟩
def right06 : Slab:=⟨(19236221067553/90858070773600),.high,.endpoint .flip,.endpoint .tail⟩
def right07 : Slab:=⟨(9866667920467/45429035386800),.high,.endpoint .flip,.endpoint .tail⟩
def right08 : Slab:=⟨(1295472836731/5678629423350),.high,.endpoint .flip,.endpoint .tail⟩
def right09 : Slab:=⟨(3761152/11914725),.high,.endpoint .flip,.endpoint .tail⟩
def rightSlabs : List Slab:=[right00,right01,right02,right03,right04,right05,right06,right07,right08,right09]
theorem charges : MultipliersCheck left=true ∧ MultipliersCheck right=true:=by decide +kernel
end SparseHalfSuite.Correlated056030
#print axioms SparseHalfSuite.Correlated056030.charges
