import ThirdColourKernel

namespace SparseHalfSuite.Graphon.Third.Palette

def shades03 : Fin 3 → List ℕ := ![[225, 353, 609, 417, 673, 801, 449, 705, 833, 897, 480, 736, 864, 928, 960], [30, 1038, 2062, 1046, 2070, 3078, 1050, 2074, 3082, 3090, 1052, 2076, 3084, 3092, 3096], [774]]
theorem clean03 : Verified 5227971684440495265316057180787798767964190 shades03 Table03.neighbours := by decide +kernel

def shades04 : Fin 3 → List ℕ := ![[225, 609, 417, 801, 1313, 1569, 1793, 1824], [30, 1038, 2062, 2070, 774, 1286, 1542, 1794, 1796], [2241, 2074, 2076, 216, 2136, 2200, 2248, 240, 2256]]
theorem clean04 : Verified 9933800048689238124286825738043313819095070 shades04 Table04.neighbours := by decide +kernel

def shades05 : Fin 3 → List ℕ := ![[225, 353, 609, 417, 673, 801, 449, 705, 833, 897, 480, 736, 864, 928, 960], [30, 1038, 2062, 1046, 2070, 3078, 1050, 2074, 3082, 3090, 1052, 2076, 3084, 3092, 3096], []]
theorem clean05 : Verified 5227971684440178584741978575584475491471390 shades05 Table05.neighbours := by decide +kernel

def shades06 : Fin 3 → List ℕ := ![[225, 353, 417, 449, 1217, 1345, 1409, 1416, 480, 1472], [30, 1038, 2062, 534, 2070, 2566, 2074, 1290, 2076, 1164], [609, 2593, 2578, 2580, 624, 2608]]
theorem clean06 : Verified 8017797392057680267215903280049771470786590 shades06 Table06.neighbours := by decide +kernel

def shades07 : Fin 3 → List ℕ := ![[225, 353, 609, 417, 673, 801, 449, 705, 833, 897, 480, 736, 864, 928, 960], [30, 1038, 2062, 1046, 2070, 3078, 1050, 2074, 3082, 3090, 1052, 2076, 3084, 3092, 3096], []]
theorem clean07 : Verified 5227971684440178430037252578764897827819550 shades07 Table07.neighbours := by decide +kernel

def shades08 : Fin 3 → List ℕ := ![[225, 353, 609, 673, 2337, 705, 1217, 1601, 1665, 736], [30, 2062, 2070, 282, 2074, 2314, 2322, 2076, 2328, 2352], [1038, 1542, 1668, 1728]]
theorem clean08 : Verified 9411253980487583020905704981552757757317150 shades08 Table08.neighbours := by decide +kernel

def shades09 : Fin 3 → List ℕ := ![[225, 353, 673, 801, 1313, 1569, 1793, 1824], [30, 1038, 2062, 2070, 1542, 2074, 1290, 1794], [2241, 2076, 2196, 2136, 240, 2256]]
theorem clean09 : Verified 9933800027924799506718392217597943953100830 shades09 Table09.neighbours := by decide +kernel

def shades10 : Fin 3 → List ℕ := ![[225, 353, 417, 673, 801, 1569, 449, 897, 480, 928], [30, 2062, 1046, 2070, 1542, 3078, 2074, 3090, 2076, 3092], [2136, 456]]
theorem clean10 : Verified 5053119405424836096612612488411650689208350 shades10 Table10.neighbours := by decide +kernel

def shades12 : Fin 3 → List ℕ := ![[225, 353, 673, 801, 1345, 368], [2689, 2062, 2570, 2188, 680, 2696], [30, 1046, 3078, 1298, 1108, 1360]]
theorem clean12 : Verified 2004486811207553207895400990714308707880990 shades12 Table12.neighbours := by decide +kernel

end SparseHalfSuite.Graphon.Third.Palette
#print axioms SparseHalfSuite.Graphon.Third.Palette.clean03
#print axioms SparseHalfSuite.Graphon.Third.Palette.clean04
#print axioms SparseHalfSuite.Graphon.Third.Palette.clean05
#print axioms SparseHalfSuite.Graphon.Third.Palette.clean06
#print axioms SparseHalfSuite.Graphon.Third.Palette.clean07
#print axioms SparseHalfSuite.Graphon.Third.Palette.clean08
#print axioms SparseHalfSuite.Graphon.Third.Palette.clean09
#print axioms SparseHalfSuite.Graphon.Third.Palette.clean10
#print axioms SparseHalfSuite.Graphon.Third.Palette.clean12
