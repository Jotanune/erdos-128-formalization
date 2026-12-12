import Projection.Pieces
import Projection.Deck

namespace L128.Bound23.Price.Projection
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 262144
set_option Elab.async false

def savedR : Array ℕ := bundleData% "data/projection/deckR.bin" 10 410
def readR (i : ℕ) := pieces 8 (savedR[i]?.getD 0)

def savedD : Array ℕ := bundleData% "data/projection/deckD.bin" 12 1897
def readD (i : ℕ) := pieces 9 (savedD[i]?.getD 0)

def savedF : Array ℕ := bundleData% "data/projection/deckF.bin" 90 1897
def readF (i : ℕ) := pieces 72 (savedF[i]?.getD 0)

def savedM : Array ℕ := bundleData% "data/projection/deckM.bin" 113 12172
def readM (i : ℕ) := pieces 90 (savedM[i]?.getD 0)

end L128.Bound23.Price.Projection
