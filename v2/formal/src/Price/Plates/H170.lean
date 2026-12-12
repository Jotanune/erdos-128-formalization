import Price.Atlas
namespace L128.Bound23.Price.Atlas
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false
def tray170 : Tray := atlasData% "data/trays/H170.bin"
def tray171 : Tray := atlasData% "data/trays/H171.bin"
def tray172 : Tray := atlasData% "data/trays/H172.bin"
def tray173 : Tray := atlasData% "data/trays/H173.bin"
def tray174 : Tray := atlasData% "data/trays/H174.bin"
def tray175 : Tray := atlasData% "data/trays/H175.bin"
def tray176 : Tray := atlasData% "data/trays/H176.bin"
def tray177 : Tray := atlasData% "data/trays/H177.bin"
def tray178 : Tray := atlasData% "data/trays/H178.bin"
def tray179 : Tray := atlasData% "data/trays/H179.bin"
def band170 : Sheet := (combine 175 (combine 172 (combine 171 (fun _ => tray170) (fun _ => tray171)) (combine 173 (fun _ => tray172) (combine 174 (fun _ => tray173) (fun _ => tray174)))) (combine 177 (combine 176 (fun _ => tray175) (fun _ => tray176)) (combine 178 (fun _ => tray177) (combine 179 (fun _ => tray178) (fun _ => tray179)))))
theorem band170_correct : Proof 170 180 band170 := confirm (by native_decide)
#print axioms band170_correct
end L128.Bound23.Price.Atlas
