import Colours.Reader

/-! Gram entries, signed columns and nonnegative scalar coefficients. -/
namespace L128.Colours.Data
open L128.Balance.Gram (MatrixBlock Booklet catalogue)

def block0 : MatrixBlock := colourBlockData% "data/colours/block00.bin"
def block1 : MatrixBlock := colourBlockData% "data/colours/block01.bin"
def block2 : MatrixBlock := colourBlockData% "data/colours/block02.bin"
def block3 : MatrixBlock := colourBlockData% "data/colours/block03.bin"
def block4 : MatrixBlock := colourBlockData% "data/colours/block04.bin"
def block5 : MatrixBlock := colourBlockData% "data/colours/block05.bin"
def block6 : MatrixBlock := colourBlockData% "data/colours/block06.bin"
def block7 : MatrixBlock := colourBlockData% "data/colours/block07.bin"
def block8 : MatrixBlock := colourBlockData% "data/colours/block08.bin"
def block9 : MatrixBlock := colourBlockData% "data/colours/block09.bin"
def block10 : MatrixBlock := colourBlockData% "data/colours/block10.bin"
def block11 : MatrixBlock := colourBlockData% "data/colours/block11.bin"
def block12 : MatrixBlock := colourBlockData% "data/colours/block12.bin"
def block13 : MatrixBlock := colourBlockData% "data/colours/block13.bin"
def block14 : MatrixBlock := colourBlockData% "data/colours/block14.bin"
def block15 : MatrixBlock := colourBlockData% "data/colours/block15.bin"
def block16 : MatrixBlock := colourBlockData% "data/colours/block16.bin"
def block17 : MatrixBlock := colourBlockData% "data/colours/block17.bin"
def block18 : MatrixBlock := colourBlockData% "data/colours/block18.bin"
def block19 : MatrixBlock := colourBlockData% "data/colours/block19.bin"
def block20 : MatrixBlock := colourBlockData% "data/colours/block20.bin"
def block21 : MatrixBlock := colourBlockData% "data/colours/block21.bin"
def block22 : MatrixBlock := colourBlockData% "data/colours/block22.bin"
def block23 : MatrixBlock := colourBlockData% "data/colours/block23.bin"
def block24 : MatrixBlock := colourBlockData% "data/colours/block24.bin"
def block25 : MatrixBlock := colourBlockData% "data/colours/block25.bin"
def block26 : MatrixBlock := colourBlockData% "data/colours/block26.bin"
def block27 : MatrixBlock := colourBlockData% "data/colours/block27.bin"
def block28 : MatrixBlock := colourBlockData% "data/colours/block28.bin"
def block29 : MatrixBlock := colourBlockData% "data/colours/block29.bin"
def block30 : MatrixBlock := colourBlockData% "data/colours/block30.bin"
def block31 : MatrixBlock := colourBlockData% "data/colours/block31.bin"
def block32 : MatrixBlock := colourBlockData% "data/colours/block32.bin"
def block33 : MatrixBlock := colourBlockData% "data/colours/block33.bin"
def block34 : MatrixBlock := colourBlockData% "data/colours/block34.bin"
def block35 : MatrixBlock := colourBlockData% "data/colours/block35.bin"
def block36 : MatrixBlock := colourBlockData% "data/colours/block36.bin"
def block37 : MatrixBlock := colourBlockData% "data/colours/block37.bin"
def block38 : MatrixBlock := colourBlockData% "data/colours/block38.bin"
def block39 : MatrixBlock := colourBlockData% "data/colours/block39.bin"
def block40 : MatrixBlock := colourBlockData% "data/colours/block40.bin"
def block41 : MatrixBlock := colourBlockData% "data/colours/block41.bin"
def block42 : MatrixBlock := colourBlockData% "data/colours/block42.bin"
def block43 : MatrixBlock := colourBlockData% "data/colours/block43.bin"
def block44 : MatrixBlock := colourBlockData% "data/colours/block44.bin"
def block45 : MatrixBlock := colourBlockData% "data/colours/block45.bin"
def block46 : MatrixBlock := colourBlockData% "data/colours/block46.bin"
def block47 : MatrixBlock := colourBlockData% "data/colours/block47.bin"
def block48 : MatrixBlock := colourBlockData% "data/colours/block48.bin"
def block49 : MatrixBlock := colourBlockData% "data/colours/block49.bin"
def block50 : MatrixBlock := colourBlockData% "data/colours/block50.bin"
def block51 : MatrixBlock := colourBlockData% "data/colours/block51.bin"
def block52 : MatrixBlock := colourBlockData% "data/colours/block52.bin"
def block53 : MatrixBlock := colourBlockData% "data/colours/block53.bin"
def block54 : MatrixBlock := colourBlockData% "data/colours/block54.bin"
def block55 : MatrixBlock := colourBlockData% "data/colours/block55.bin"
def block56 : MatrixBlock := colourBlockData% "data/colours/block56.bin"
def block57 : MatrixBlock := colourBlockData% "data/colours/block57.bin"
def block58 : MatrixBlock := colourBlockData% "data/colours/block58.bin"
def block59 : MatrixBlock := colourBlockData% "data/colours/block59.bin"
def block60 : MatrixBlock := colourBlockData% "data/colours/block60.bin"
def block61 : MatrixBlock := colourBlockData% "data/colours/block61.bin"
def block62 : MatrixBlock := colourBlockData% "data/colours/block62.bin"
def block63 : MatrixBlock := colourBlockData% "data/colours/block63.bin"
def block64 : MatrixBlock := colourBlockData% "data/colours/block64.bin"
def block65 : MatrixBlock := colourBlockData% "data/colours/block65.bin"

def g0 : Booklet := catalogue 1 [block0]
def g2 : Booklet := catalogue 18 [block1,block2,block3]
def g4 : Booklet := catalogue 5184 [block4,block5,block6,block7,block8,block9,block10,block11,block12,block13,block14,block15,block16,block17,block18,block19,block20,block21,block22,block23,block24,block25]
def s1 : Booklet := catalogue 3 [block27]
def t1 : Booklet := catalogue 3 [block26]
def s3 : Booklet := catalogue 216 [block29,block31,block33,block35,block37,block39,block41,block43,block45,block47,block49,block51,block53]
def t3 : Booklet := catalogue 216 [block28,block30,block32,block34,block36,block38,block40,block42,block44,block46,block48,block50,block52]
def n0 : Booklet := catalogue 18 [block54,block58,block62]
def n1 : Booklet := catalogue 18 [block55,block59,block63]
def n2 : Booklet := catalogue 18 [block56,block60,block64]
def n3 : Booklet := catalogue 18 [block57,block61,block65]

def rowE : Sparse := colourTableData% "data/colours/E.bin"
def rowJ : Sparse := colourTableData% "data/colours/J.bin"
def rowR : Sparse := colourTableData% "data/colours/R.bin"
def rowSZG : Sparse := colourTableData% "data/colours/SZG.bin"
def rowSZV : Sparse := colourTableData% "data/colours/SZV.bin"
def rowV : Sparse := colourTableData% "data/colours/V.bin"
def rowdeg : Sparse := colourTableData% "data/colours/deg.bin"
def rowpairs : Sparse := colourTableData% "data/colours/pairs.bin"
def rowsideG : Sparse := colourTableData% "data/colours/sideG.bin"
def rowsideV : Sparse := colourTableData% "data/colours/sideV.bin"
def rowsize : Sparse := colourTableData% "data/colours/size.bin"
def rowslope : Sparse := colourTableData% "data/colours/slope.bin"
def rowtoward : Sparse := colourTableData% "data/colours/toward.bin"
def rowwindowG : Sparse := colourTableData% "data/colours/windowG.bin"
def rowwindowV : Sparse := colourTableData% "data/colours/windowV.bin"

def witness : Dossier :=
  ⟨rowsize.atKey,rowpairs.atKey,rowdeg.atKey,rowR.atKey,rowslope.atKey,
   (fun k=>combine rowsideG rowwindowG k 0),(fun k=>band rowSZG k 0),
   combine rowsideV rowwindowV,band rowSZV,
   (fun k=>(rowtoward.twist k 0,rowtoward.twist k 6)),
   rowE.fixed,rowJ.fixed,rowV.fixed,
   g0,g2,g4,s1,t1,s3,t3,n0,n1,n2,n3⟩

end L128.Colours.Data
