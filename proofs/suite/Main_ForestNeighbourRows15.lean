import Main_ForestNeighbourRecord
namespace SparseHalfSuite.ForestNeighbourRows15
open SparseHalfSuite.Cuts SparseHalfSuite.Cuts.NeighbourExpressions
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def rows0960 : List (OuterRecord × Witness) := [
  (⟨(9753/25600), (977/2560), (1/2), (5/8), (1/25), (2/47), 0, 1⟩, .quadratic (-230203/268435456) (-34709/268435456)),
  (⟨(39029/102400), (19523/51200), (5/8), (11/16), (1/25), (2/47), 0, 1⟩, .quadratic (531207/67108864) (-8443/268435456))]
theorem rows0960_exclude : rows0960.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows0962 : List (OuterRecord × Witness) := [
  (⟨(9753/25600), (39029/102400), (5/8), (11/16), (1/25), (2/47), 0, 1⟩, .quadratic (947819/134217728) (-11537/268435456)),
  (⟨(7799/20480), (9753/25600), (5/8), (11/16), (1/25), (2/47), 0, 1⟩, .quadratic (1666517/268435456) (-14635/268435456))]
theorem rows0962_exclude : rows0962.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows0964 : List (OuterRecord × Witness) := [
  (⟨(19489/51200), (7799/20480), (5/8), (11/16), (1/25), (2/47), 0, 1⟩, .quadratic (179683/33554432) (-8869/134217728)),
  (⟨(1217/3200), (9753/25600), (1/2), (5/8), (1/25), (2/47), 0, 1⟩, .quadratic (-573093/134217728) (-46803/268435456))]
theorem rows0964_exclude : rows0964.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows0966 : List (OuterRecord × Witness) := [
  (⟨(1217/3200), (19489/51200), (5/8), (11/16), (1/25), (2/47), 0, 1⟩, .quadratic (769383/268435456) (-1291/268435456)),
  (⟨(1217/3200), (977/2560), 0, (1/2), (1/25), (2/47), 0, 1⟩, .quadratic (-4239405/134217728) (-66761/134217728))]
theorem rows0966_exclude : rows0966.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows0968 : List (OuterRecord × Witness) := [
  (⟨(3891/10240), (1217/3200), (5/8), (11/16), (1/25), (2/47), 0, 1⟩, .quadratic (156161/134217728) (-951/33554432)),
  (⟨(9719/25600), (1217/3200), (1/2), (5/8), (1/25), (2/47), 0, 1⟩, .quadratic (-2060815/268435456) (-29477/134217728))]
theorem rows0968_exclude : rows0968.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows0970 : List (OuterRecord × Witness) := [
  (⟨(9719/25600), (3891/10240), (5/8), (11/16), (1/25), (2/47), 0, 1⟩, .quadratic (-18059/33554432) (-6971/134217728)),
  (⟨(19421/51200), (9719/25600), (5/8), (11/16), (1/25), (2/47), 0, 1⟩, .quadratic (-75125/33554432) (-20291/268435456))]
theorem rows0970_exclude : rows0970.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows0972 : List (OuterRecord × Witness) := [
  (⟨(4851/12800), (9719/25600), (1/2), (5/8), (1/25), (2/47), 0, 1⟩, .quadratic (-2974105/268435456) (-35579/134217728)),
  (⟨(4851/12800), (19421/51200), (5/8), (11/16), (1/25), (2/47), 0, 1⟩, .quadratic (-66079/16777216) (-26657/268435456))]
theorem rows0972_exclude : rows0972.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows0974 : List (OuterRecord × Witness) := [
  (⟨(4851/12800), (1217/3200), 0, (1/2), (1/25), (2/47), 0, 1⟩, .quadratic (-10312587/268435456) (-77761/134217728)),
  (⟨(19387/51200), (4851/12800), (5/8), (11/16), (1/25), (2/47), 0, 1⟩, .quadratic (-1513265/268435456) (-16519/134217728))]
theorem rows0974_exclude : rows0974.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows0976 : List (OuterRecord × Witness) := [
  (⟨(2417/6400), (4851/12800), (1/2), (5/8), (1/25), (2/47), 0, 1⟩, .quadratic (-5617697/268435456) (-2157/67108864)),
  (⟨(1937/5120), (19387/51200), (5/8), (11/16), (1/25), (2/47), 0, 1⟩, .quadratic (-1969005/268435456) (-39433/268435456))]
theorem rows0976_exclude : rows0976.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows0978 : List (OuterRecord × Witness) := [
  (⟨(2417/6400), (1937/5120), (5/8), (11/16), (1/25), (2/47), 0, 1⟩, .quadratic (-1646033/134217728) (-8185/268435456)),
  (⟨(2417/6400), (4851/12800), 0, (1/2), (1/25), (2/47), 0, 1⟩, .quadratic (-3033969/67108864) (-177641/268435456))]
theorem rows0978_exclude : rows0978.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows0980 : List (OuterRecord × Witness) := [
  (⟨(9651/25600), (2417/6400), (5/8), (11/16), (1/25), (2/47), 0, 1⟩, .quadratic (-4199515/268435456) (-10691/134217728)),
  (⟨(4817/12800), (2417/6400), (1/2), (5/8), (1/25), (2/47), 0, 1⟩, .quadratic (-928373/33554432) (-34573/268435456))]
theorem rows0980_exclude : rows0980.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows0982 : List (OuterRecord × Witness) := [
  (⟨(3857/10240), (38587/102400), (5/8), (3/4), (1/25), (2/47), 0, 1⟩, .quadratic (-148127/8388608) (-97/4194304)),
  (⟨(4817/12800), (2417/6400), 0, (1/2), (1/25), (2/47), 0, 1⟩, .quadratic (-13948831/268435456) (-99931/134217728))]
theorem rows0982_exclude : rows0982.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows0984 : List (OuterRecord × Witness) := [
  (⟨(3/8), (4817/12800), 0, (1/2), (1/25), (2/47), 0, 1⟩, .quadratic (-984475/16777216) (-222173/268435456)),
  (⟨(143/384), (3/8), 0, (1/2), (1/25), (2/47), 0, 1⟩, .quadratic (-9967467/134217728) (-55947/134217728))]
theorem rows0984_exclude : rows0984.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows0986 : List (OuterRecord × Witness) := [
  (⟨(1141/3072), (761/2048), (3/4), (13/16), (1/25), (2/47), 0, 1⟩, .quadratic (-10312979/268435456) (-6355/67108864)),
  (⟨(2281/6144), (1141/3072), (3/4), (13/16), (1/25), (2/47), 0, 1⟩, .quadratic (-10530313/268435456) (-14139/134217728))]
theorem rows0986_exclude : rows0986.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows0988 : List (OuterRecord × Witness) := [
  (⟨(95/256), (2281/6144), (3/4), (13/16), (1/25), (2/47), 0, 1⟩, .quadratic (-10747449/268435456) (-31107/268435456)),
  (⟨(71/192), (143/384), 0, (1/2), (1/25), (2/47), 0, 1⟩, .quadratic (-23456325/268435456) (-152483/268435456))]
theorem rows0988_exclude : rows0988.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows0990 : List (OuterRecord × Witness) := [
  (⟨(2279/6144), (95/256), (3/4), (13/16), (1/25), (2/47), 0, 1⟩, .quadratic (-10964385/268435456) (-33907/268435456)),
  (⟨(1139/3072), (2279/6144), (3/4), (13/16), (1/25), (2/47), 0, 1⟩, .quadratic (-11181123/268435456) (-18339/134217728))]
theorem rows0990_exclude : rows0990.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows0992 : List (OuterRecord × Witness) := [
  (⟨(759/2048), (1139/3072), (3/4), (13/16), (1/25), (2/47), 0, 1⟩, .quadratic (-11397661/268435456) (-39421/268435456)),
  (⟨(569/1536), (759/2048), (3/4), (13/16), (1/25), (2/47), 0, 1⟩, .quadratic (-11613999/268435456) (-5267/33554432))]
theorem rows0992_exclude : rows0992.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows0994 : List (OuterRecord × Witness) := [
  (⟨(569/1536), (95/256), (1/2), (3/4), (1/25), (2/47), 0, 1⟩, .quadratic (-3985243/67108864) (-61939/268435456)),
  (⟨(2275/6144), (569/1536), (3/4), (13/16), (1/25), (2/47), 0, 1⟩, .quadratic (-1478767/33554432) (-22411/134217728))]
theorem rows0994_exclude : rows0994.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows0996 : List (OuterRecord × Witness) := [
  (⟨(379/1024), (2275/6144), (3/4), (13/16), (1/25), (2/47), 0, 1⟩, .quadratic (-12046073/268435456) (-5935/33554432)),
  (⟨(2273/6144), (379/1024), (3/4), (13/16), (1/25), (2/47), 0, 1⟩, .quadratic (-766363/16777216) (-50111/268435456))]
theorem rows0996_exclude : rows0996.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows0998 : List (OuterRecord × Witness) := [
  (⟨(71/192), (2273/6144), (3/4), (13/16), (1/25), (2/47), 0, 1⟩, .quadratic (-12477341/268435456) (-26357/134217728)),
  (⟨(71/192), (569/1536), (1/2), (3/4), (1/25), (2/47), 0, 1⟩, .quadratic (-8405847/134217728) (-18061/67108864))]
theorem rows0998_exclude : rows0998.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows1000 : List (OuterRecord × Witness) := [
  (⟨(757/2048), (71/192), (3/4), (13/16), (1/25), (2/47), 0, 1⟩, .quadratic (-12692673/268435456) (-27645/134217728)),
  (⟨(1135/3072), (757/2048), (3/4), (13/16), (1/25), (2/47), 0, 1⟩, .quadratic (-6453901/134217728) (-28919/134217728))]
theorem rows1000_exclude : rows1000.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows1002 : List (OuterRecord × Witness) := [
  (⟨(189/512), (1135/3072), (3/4), (13/16), (1/25), (2/47), 0, 1⟩, .quadratic (-13542147/268435456) (-42743/268435456)),
  (⟨(189/512), (71/192), (1/2), (3/4), (1/25), (2/47), 0, 1⟩, .quadratic (-17680517/268435456) (-82145/268435456))]
theorem rows1002_exclude : rows1002.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows1004 : List (OuterRecord × Witness) := [
  (⟨(1133/3072), (189/512), (3/4), (13/16), (1/25), (2/47), 0, 1⟩, .quadratic (-6985651/134217728) (-23857/134217728)),
  (⟨(283/768), (1133/3072), (3/4), (13/16), (1/25), (2/47), 0, 1⟩, .quadratic (-7199821/134217728) (-13145/67108864))]
theorem rows1004_exclude : rows1004.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows1006 : List (OuterRecord × Witness) := [
  (⟨(283/768), (189/512), (1/2), (3/4), (1/25), (2/47), 0, 1⟩, .quadratic (-18547411/268435456) (-45827/134217728)),
  (⟨(47/128), (71/192), 0, (1/2), (1/25), (2/47), 0, 1⟩, .quadratic (-13486759/134217728) (-94787/134217728))]
theorem rows1006_exclude : rows1006.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows1008 : List (OuterRecord × Witness) := [
  (⟨(377/1024), (283/768), (3/4), (13/16), (1/25), (2/47), 0, 1⟩, .quadratic (-14827163/268435456) (-28671/134217728)),
  (⟨(565/1536), (377/1024), (3/4), (13/16), (1/25), (2/47), 0, 1⟩, .quadratic (-7626931/134217728) (-3875/16777216))]
theorem rows1008_exclude : rows1008.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows1010 : List (OuterRecord × Witness) := [
  (⟨(565/1536), (283/768), (1/2), (3/4), (1/25), (2/47), 0, 1⟩, .quadratic (-19412347/268435456) (-25195/67108864)),
  (⟨(47/128), (565/1536), (1/2), (3/4), (1/25), (2/47), 0, 1⟩, .quadratic (-10130883/134217728) (-111131/268435456))]
theorem rows1010_exclude : rows1010.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows1012 : List (OuterRecord × Witness) := [
  (⟨(563/1536), (47/128), (1/2), (3/4), (1/25), (2/47), 0, 1⟩, .quadratic (-20904791/268435456) (-146953/268435456)),
  (⟨(281/768), (563/1536), (1/2), (3/4), (1/25), (2/47), 0, 1⟩, .quadratic (-21790197/268435456) (-182099/268435456))]
theorem rows1012_exclude : rows1012.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows1014 : List (OuterRecord × Witness) := [
  (⟨(35/96), (47/128), 0, (1/2), (1/25), (2/47), 0, 1⟩, .quadratic (-29869483/268435456) (-292423/268435456)),
  (⟨(1123/3072), (281/768), (3/4), (7/8), (1/25), (2/47), 0, 1⟩, .quadratic (-18992241/268435456) (-95235/268435456))]
theorem rows1014_exclude : rows1014.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows1016 : List (OuterRecord × Witness) := [
  (⟨(187/512), (1123/3072), (3/4), (7/8), (1/25), (2/47), 0, 1⟩, .quadratic (-19474407/268435456) (-115213/268435456)),
  (⟨(35/96), (281/768), (1/2), (3/4), (1/25), (2/47), 0, 1⟩, .quadratic (-3011989/33554432) (-88081/134217728))]
theorem rows1016_exclude : rows1016.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows1018 : List (OuterRecord × Witness) := [
  (⟨(35/96), (187/512), (3/4), (7/8), (1/25), (2/47), 0, 1⟩, .quadratic (-20654651/268435456) (-116523/268435456)),
  (⟨(559/1536), (35/96), (3/4), (7/8), (1/25), (2/47), 0, 1⟩, .quadratic (-21617367/268435456) (-38923/67108864))]
theorem rows1018_exclude : rows1018.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows1020 : List (OuterRecord × Witness) := [
  (⟨(93/256), (35/96), (1/2), (3/4), (1/25), (2/47), 0, 1⟩, .quadratic (-6465093/67108864) (-244017/268435456)),
  (⟨(93/256), (559/1536), (3/4), (7/8), (1/25), (2/47), 0, 1⟩, .quadratic (-22580037/268435456) (-194211/268435456))]
theorem rows1020_exclude : rows1020.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

def rows1022 : List (OuterRecord × Witness) := [
  (⟨(139/384), (35/96), 0, (1/2), (1/25), (2/47), 0, 1⟩, .quadratic (-4095529/33554432) (-195121/134217728)),
  (⟨(139/384), (93/256), (1/2), (3/4), (1/25), (2/47), 0, 1⟩, .quadratic (-27624509/268435456) (-19363/16777216))]
theorem rows1022_exclude : rows1022.all (fun a=>recordCheck a.1 (49/2000) a.2)=true := by decide +kernel

end SparseHalfSuite.ForestNeighbourRows15
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows0960_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows0962_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows0964_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows0966_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows0968_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows0970_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows0972_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows0974_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows0976_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows0978_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows0980_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows0982_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows0984_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows0986_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows0988_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows0990_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows0992_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows0994_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows0996_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows0998_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows1000_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows1002_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows1004_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows1006_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows1008_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows1010_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows1012_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows1014_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows1016_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows1018_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows1020_exclude
#print axioms SparseHalfSuite.ForestNeighbourRows15.rows1022_exclude
