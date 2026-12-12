import Balance.Gram.Reader

/-! Blocks are expressed in the order of the least mask in each
free-position orbit. The factor and matrix tables both use this order. -/
namespace L128.Balance.Gram

def block1 : MatrixBlock := sevenBlockData% "data/balance/gram/block01.bin"
def block2 : MatrixBlock := sevenBlockData% "data/balance/gram/block02.bin"
def block3 : MatrixBlock := sevenBlockData% "data/balance/gram/block03.bin"
def block4 : MatrixBlock := sevenBlockData% "data/balance/gram/block04.bin"
def block5 : MatrixBlock := sevenBlockData% "data/balance/gram/block05.bin"
def block6 : MatrixBlock := sevenBlockData% "data/balance/gram/block06.bin"
def block7 : MatrixBlock := sevenBlockData% "data/balance/gram/block07.bin"
def block8 : MatrixBlock := sevenBlockData% "data/balance/gram/block08.bin"
def block9 : MatrixBlock := sevenBlockData% "data/balance/gram/block09.bin"
def block10 : MatrixBlock := sevenBlockData% "data/balance/gram/block10.bin"
def block11 : MatrixBlock := sevenBlockData% "data/balance/gram/block11.bin"
def block12 : MatrixBlock := sevenBlockData% "data/balance/gram/block12.bin"
def block13 : MatrixBlock := sevenBlockData% "data/balance/gram/block13.bin"
def block14 : MatrixBlock := sevenBlockData% "data/balance/gram/block14.bin"
def block15 : MatrixBlock := sevenBlockData% "data/balance/gram/block15.bin"
def block16 : MatrixBlock := sevenBlockData% "data/balance/gram/block16.bin"
def block17 : MatrixBlock := sevenBlockData% "data/balance/gram/block17.bin"
def block18 : MatrixBlock := sevenBlockData% "data/balance/gram/block18.bin"

def one := catalogue 1 [block18]
def three := catalogue 8 [block15,block16,block17]
def five := catalogue 1024 [block1,block2,block3,block4,block5,block6,block7,block8,
  block9,block10,block11,block12,block13,block14]

def values : Array Int := sevenCostData% "data/balance/gram/costs.bin"
def costs (j : ℕ) : ℤ := values.getD j 0

end L128.Balance.Gram
