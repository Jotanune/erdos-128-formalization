import Density.Reader

namespace L128.Density.Data
open L128.Balance.Gram (Booklet MatrixBlock catalogue)

def g0_0 : MatrixBlock := densityGramData% "data/density/g0_0.bin"

def gs0 : List MatrixBlock := [g0_0]
def d0 : Booklet := catalogue 1 gs0

def g2_0 : MatrixBlock := densityGramData% "data/density/g2_0.bin"
def g2_1 : MatrixBlock := densityGramData% "data/density/g2_1.bin"

def gs2 : List MatrixBlock := [g2_0,g2_1]
def d2 : Booklet := catalogue 2 gs2

def g4_0 : MatrixBlock := densityGramData% "data/density/g4_0.bin"
def g4_1 : MatrixBlock := densityGramData% "data/density/g4_1.bin"
def g4_2 : MatrixBlock := densityGramData% "data/density/g4_2.bin"
def g4_3 : MatrixBlock := densityGramData% "data/density/g4_3.bin"
def g4_4 : MatrixBlock := densityGramData% "data/density/g4_4.bin"
def g4_5 : MatrixBlock := densityGramData% "data/density/g4_5.bin"
def g4_6 : MatrixBlock := densityGramData% "data/density/g4_6.bin"

def gs4 : List MatrixBlock := [g4_0,g4_1,g4_2,g4_3,g4_4,g4_5,g4_6]
def d4 : Booklet := catalogue 64 gs4

def g6_0 : MatrixBlock := densityGramData% "data/density/g6_0.bin"
def g6_1 : MatrixBlock := densityGramData% "data/density/g6_1.bin"
def g6_2 : MatrixBlock := densityGramData% "data/density/g6_2.bin"
def g6_3 : MatrixBlock := densityGramData% "data/density/g6_3.bin"
def g6_4 : MatrixBlock := densityGramData% "data/density/g6_4.bin"
def g6_5 : MatrixBlock := densityGramData% "data/density/g6_5.bin"
def g6_6 : MatrixBlock := densityGramData% "data/density/g6_6.bin"
def g6_7 : MatrixBlock := densityGramData% "data/density/g6_7.bin"
def g6_8 : MatrixBlock := densityGramData% "data/density/g6_8.bin"
def g6_9 : MatrixBlock := densityGramData% "data/density/g6_9.bin"
def g6_10 : MatrixBlock := densityGramData% "data/density/g6_10.bin"
def g6_11 : MatrixBlock := densityGramData% "data/density/g6_11.bin"
def g6_12 : MatrixBlock := densityGramData% "data/density/g6_12.bin"
def g6_13 : MatrixBlock := densityGramData% "data/density/g6_13.bin"
def g6_14 : MatrixBlock := densityGramData% "data/density/g6_14.bin"
def g6_15 : MatrixBlock := densityGramData% "data/density/g6_15.bin"
def g6_16 : MatrixBlock := densityGramData% "data/density/g6_16.bin"
def g6_17 : MatrixBlock := densityGramData% "data/density/g6_17.bin"
def g6_18 : MatrixBlock := densityGramData% "data/density/g6_18.bin"
def g6_19 : MatrixBlock := densityGramData% "data/density/g6_19.bin"
def g6_20 : MatrixBlock := densityGramData% "data/density/g6_20.bin"
def g6_21 : MatrixBlock := densityGramData% "data/density/g6_21.bin"
def g6_22 : MatrixBlock := densityGramData% "data/density/g6_22.bin"
def g6_23 : MatrixBlock := densityGramData% "data/density/g6_23.bin"
def g6_24 : MatrixBlock := densityGramData% "data/density/g6_24.bin"
def g6_25 : MatrixBlock := densityGramData% "data/density/g6_25.bin"
def g6_26 : MatrixBlock := densityGramData% "data/density/g6_26.bin"
def g6_27 : MatrixBlock := densityGramData% "data/density/g6_27.bin"
def g6_28 : MatrixBlock := densityGramData% "data/density/g6_28.bin"
def g6_29 : MatrixBlock := densityGramData% "data/density/g6_29.bin"
def g6_30 : MatrixBlock := densityGramData% "data/density/g6_30.bin"
def g6_31 : MatrixBlock := densityGramData% "data/density/g6_31.bin"
def g6_32 : MatrixBlock := densityGramData% "data/density/g6_32.bin"
def g6_33 : MatrixBlock := densityGramData% "data/density/g6_33.bin"
def g6_34 : MatrixBlock := densityGramData% "data/density/g6_34.bin"
def g6_35 : MatrixBlock := densityGramData% "data/density/g6_35.bin"
def g6_36 : MatrixBlock := densityGramData% "data/density/g6_36.bin"
def g6_37 : MatrixBlock := densityGramData% "data/density/g6_37.bin"

def gs6 : List MatrixBlock := [g6_0,g6_1,g6_2,g6_3,g6_4,g6_5,g6_6,g6_7,g6_8,g6_9,g6_10,g6_11,g6_12,g6_13,g6_14,g6_15,g6_16,g6_17,g6_18,g6_19,g6_20,g6_21,g6_22,g6_23,g6_24,g6_25,g6_26,g6_27,g6_28,g6_29,g6_30,g6_31,g6_32,g6_33,g6_34,g6_35,g6_36,g6_37]
def d6 : Booklet := catalogue 32768 gs6

def s4_0 : Seal := densitySealData% "data/density/s4_0.bin"
def s4_1 : Seal := densitySealData% "data/density/s4_1.bin"
def s4_2 : Seal := densitySealData% "data/density/s4_2.bin"
def s4_3 : Seal := densitySealData% "data/density/s4_3.bin"
def s4_4 : Seal := densitySealData% "data/density/s4_4.bin"
def s4_5 : Seal := densitySealData% "data/density/s4_5.bin"
def s4_6 : Seal := densitySealData% "data/density/s4_6.bin"

def ss4 : List Seal := [s4_0,s4_1,s4_2,s4_3,s4_4,s4_5,s4_6]
def p4 : Shelf := shelves 64 ss4

def s6_0 : Seal := densitySealData% "data/density/s6_0.bin"
def s6_1 : Seal := densitySealData% "data/density/s6_1.bin"
def s6_2 : Seal := densitySealData% "data/density/s6_2.bin"
def s6_3 : Seal := densitySealData% "data/density/s6_3.bin"
def s6_4 : Seal := densitySealData% "data/density/s6_4.bin"
def s6_5 : Seal := densitySealData% "data/density/s6_5.bin"
def s6_6 : Seal := densitySealData% "data/density/s6_6.bin"
def s6_7 : Seal := densitySealData% "data/density/s6_7.bin"
def s6_8 : Seal := densitySealData% "data/density/s6_8.bin"
def s6_9 : Seal := densitySealData% "data/density/s6_9.bin"
def s6_10 : Seal := densitySealData% "data/density/s6_10.bin"
def s6_11 : Seal := densitySealData% "data/density/s6_11.bin"
def s6_12 : Seal := densitySealData% "data/density/s6_12.bin"
def s6_13 : Seal := densitySealData% "data/density/s6_13.bin"
def s6_14 : Seal := densitySealData% "data/density/s6_14.bin"
def s6_15 : Seal := densitySealData% "data/density/s6_15.bin"
def s6_16 : Seal := densitySealData% "data/density/s6_16.bin"
def s6_17 : Seal := densitySealData% "data/density/s6_17.bin"
def s6_18 : Seal := densitySealData% "data/density/s6_18.bin"
def s6_19 : Seal := densitySealData% "data/density/s6_19.bin"
def s6_20 : Seal := densitySealData% "data/density/s6_20.bin"
def s6_21 : Seal := densitySealData% "data/density/s6_21.bin"
def s6_22 : Seal := densitySealData% "data/density/s6_22.bin"
def s6_23 : Seal := densitySealData% "data/density/s6_23.bin"
def s6_24 : Seal := densitySealData% "data/density/s6_24.bin"
def s6_25 : Seal := densitySealData% "data/density/s6_25.bin"
def s6_26 : Seal := densitySealData% "data/density/s6_26.bin"
def s6_27 : Seal := densitySealData% "data/density/s6_27.bin"
def s6_28 : Seal := densitySealData% "data/density/s6_28.bin"
def s6_29 : Seal := densitySealData% "data/density/s6_29.bin"
def s6_30 : Seal := densitySealData% "data/density/s6_30.bin"
def s6_31 : Seal := densitySealData% "data/density/s6_31.bin"
def s6_32 : Seal := densitySealData% "data/density/s6_32.bin"
def s6_33 : Seal := densitySealData% "data/density/s6_33.bin"
def s6_34 : Seal := densitySealData% "data/density/s6_34.bin"
def s6_35 : Seal := densitySealData% "data/density/s6_35.bin"
def s6_36 : Seal := densitySealData% "data/density/s6_36.bin"
def s6_37 : Seal := densitySealData% "data/density/s6_37.bin"

def ss6 : List Seal := [s6_0,s6_1,s6_2,s6_3,s6_4,s6_5,s6_6,s6_7,s6_8,s6_9,s6_10,s6_11,s6_12,s6_13,s6_14,s6_15,s6_16,s6_17,s6_18,s6_19,s6_20,s6_21,s6_22,s6_23,s6_24,s6_25,s6_26,s6_27,s6_28,s6_29,s6_30,s6_31,s6_32,s6_33,s6_34,s6_35,s6_36,s6_37]
def p6 : Shelf := shelves 32768 ss6

def witness : Kit := ⟨d0,d2,d4,d6,p4,p6⟩

end L128.Density.Data
