import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray110 : Tray := atlasData% "data/trays/H110.bin"
def tray111 : Tray := atlasData% "data/trays/H111.bin"
def tray112 : Tray := atlasData% "data/trays/H112.bin"
def tray113 : Tray := atlasData% "data/trays/H113.bin"
def tray114 : Tray := atlasData% "data/trays/H114.bin"
def tray115 : Tray := atlasData% "data/trays/H115.bin"
def tray116 : Tray := atlasData% "data/trays/H116.bin"
def tray117 : Tray := atlasData% "data/trays/H117.bin"
def tray118 : Tray := atlasData% "data/trays/H118.bin"
def tray119 : Tray := atlasData% "data/trays/H119.bin"
def band110 : Sheet := (combine 115 (combine 112 (combine 111 (fun _ => tray110) (fun _ => tray111)) (combine 113 (fun _ => tray112) (combine 114 (fun _ => tray113) (fun _ => tray114)))) (combine 117 (combine 116 (fun _ => tray115) (fun _ => tray116)) (combine 118 (fun _ => tray117) (combine 119 (fun _ => tray118) (fun _ => tray119)))))
theorem band110_correct : Proof 110 120 band110 := confirm (by native_decide)
#print axioms band110_correct
end L128.Bound23.Price.Atlas
